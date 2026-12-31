package de.tla2b.translation;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

import de.tla2b.analysis.AbstractASTVisitor;
import de.tla2b.analysis.BOperation;
import de.tla2b.analysis.SpecAnalyser;
import de.tla2b.global.BBuiltIns;
import de.tla2b.global.BBuiltInOPs;
import de.tla2b.util.DebugUtils;
import de.tla2bAst.BAstCreator;

import tla2sany.semantic.*;

import tlc2.tool.BuiltInOPs;

import util.UniqueString;

import static tla2sany.semantic.ASTConstants.*;
import static tlc2.tool.ToolGlobals.*;

/**
 * Splits the next-state relation into B operations: at each disjunction and in the body of each
 * {@code \E x \in S} and each called action. An operation gets the name of the innermost called definition;
 * if this definition is a disjunction, its parts are numbered, e.g. Next0 and Next1.
 */
public class OperationsFinder extends AbstractASTVisitor {
	private final SpecAnalyser specAnalyser;

	private String currentName;
	private List<OpApplNode> exists;
	// a list containing all existential quantifier which will be parameters in the resulting B Machine
	private final List<OpApplNode> definitionCalls = new ArrayList<>();
	// calls of definitions (outermost first) leading to the currently visited action
	private int numberOfCallerQuans = 0;
	// number of quantifiers in exists which are outside of the innermost definition call
	private final List<BOperation> bOperations;
	private final List<String> generatedOperations = new ArrayList<>();
	private final Map<OpApplNode, OpApplNode> unchangedNodes = new HashMap<>();
	// UNCHANGED v for each [A]_v

	public OperationsFinder(SpecAnalyser specAnalyser) {
		this.specAnalyser = specAnalyser;
		this.bOperations = new ArrayList<>();
		if (specAnalyser.getNext() != null) {
			currentName = "Next";
			exists = new ArrayList<>();
			visitExprNode(specAnalyser.getNext());
		}
	}

	public void visitExprNode(ExprNode n) {
		switch (n.getKind()) {
			case OpApplKind: {
				visitOpApplNode((OpApplNode) n);
				return;
			}
			case NumeralKind:
			case DecimalKind:
				throw new RuntimeException(String.format("Expected an action (instead of a number).%n%s", n.getLocation().toString()));
			case StringKind:
				throw new RuntimeException(String.format("Expected an action (instead of a string).%n%s", n.getLocation().toString()));
			case SubstInKind:
			case AtNodeKind: // @
				throw new RuntimeException(String.format("Expected an action.%n%s", n.getLocation().toString()));
			case LetInKind: // we do not visit the local definitions
				visitExprNode(((LetInNode) n).getBody());
		}
	}

	public void visitUserDefinedNode(OpApplNode n) {
		OpDefNode def = (OpDefNode) n.getOperator();
		if (BBuiltInOPs.contains(def.getName())) {
			addOperation(def.getName().toString(), n, exists, specAnalyser);
			return;
		}

		currentName = BAstCreator.replaceDots(def.getName().toString());
		int oldNumberOfCallerQuans = numberOfCallerQuans;
		numberOfCallerQuans = exists.size();
		definitionCalls.add(n);
		visitExprNode(def.getBody());
		definitionCalls.remove(definitionCalls.size() - 1);
		numberOfCallerQuans = oldNumberOfCallerQuans;
	}

	@Override
	public void visitBuiltInNode(OpApplNode n) {
		UniqueString opname = n.getOperator().getName();
		int opcode = BuiltInOPs.getOpCode(opname);
		DebugUtils.printDebugMsg("OPCODE of " + opname + " = "+ opcode);
		switch (opcode) {
			case OPCODE_dl: // DisjList: split action further
				if (n.getArgs().length == 1) {
					visitExprOrOpArgNode(n.getArgs()[0]);
				} else {
					visitDisjuncts(n.getArgs());
				}
				return;

			case OPCODE_lor: // logical or: split action further
				visitDisjuncts(n.getArgs());
				return;

			case OPCODE_sa: // [A]_v is A \/ UNCHANGED v
				visitDisjuncts(n.getArgs()[0], unchangedNodes.computeIfAbsent(n, OperationsFinder::createUnchanged));
				return;

			case OPCODE_be: { // BoundedExists
				exists.add(n);
				visitExprOrOpArgNode(n.getArgs()[0]);
				return;
			}

			// all other action predicates:
			case OPCODE_unchanged: // UNCHANGED
			case OPCODE_eq: // =
			case OPCODE_noteq: // /=, #
			case OPCODE_neg: // Negation
			case OPCODE_lnot: // Negation
			case OPCODE_cl: // $ConjList
			case OPCODE_land: // \land
			case OPCODE_equiv: // \equiv
			case OPCODE_implies: // =>
			case OPCODE_bf: // \A x \in S : P
			case OPCODE_ue: // \E x : P
			case OPCODE_uf: // \A x : P
			case OPCODE_in: // \in
			case OPCODE_notin: // \notin
			case OPCODE_subseteq: // \subseteq - subset or equal
			case OPCODE_fa: // $FcnApply f[1] FIXME: how can FcnApply be an action?
			case OPCODE_ite: // IF THEN ELSE
			case OPCODE_case: // CASE p1 -> e1 [] p2 -> e2
			case OPCODE_aa: // <<A>>_v
				// no further decomposing: create a B operation
				addOperation(currentName, n, exists, specAnalyser);
				return;
		}

		if (opname == BBuiltIns.OP_false || opname == BBuiltIns.OP_true) {
			// FALSE: always disabled; TRUE: CHAOS
			addOperation(currentName, n, exists, specAnalyser);
			return;
		}
		throw new RuntimeException(String.format("Expected an action at '%s':%n%s", opname, n.getLocation()));
	}

	private static OpApplNode createUnchanged(OpApplNode squareAct) {
		ExprOrOpArgNode v = squareAct.getArgs()[1];
		OpApplNode unchanged = new OpApplNode(UniqueString.uniqueStringOf("UNCHANGED"), new ExprOrOpArgNode[] {v}, v.getTreeNode(), null);
		unchanged.level = 2; // action
		return unchanged;
	}

	private void visitDisjuncts(ExprOrOpArgNode... disjuncts) {
		String oldName = currentName;
		List<OpApplNode> oldExists = new ArrayList<>(exists);

		for (int i = 0; i < disjuncts.length; i++) {
			exists = new ArrayList<>(oldExists);
			currentName = oldName + i;
			visitExprOrOpArgNode(disjuncts[i]);
		}
	}

	private void addOperation(String name, OpApplNode node, List<OpApplNode> exists, SpecAnalyser specAnalyser) {
		// different actions can have the same name, e.g. local definitions (LET), but B operations need unique names
		String uniqueName = name;
		for (int i = 2; generatedOperations.contains(uniqueName); i++) {
			uniqueName = name + "_" + i;
		}
		BOperation operation = new BOperation(uniqueName, node, exists, numberOfCallerQuans, new ArrayList<>(definitionCalls), specAnalyser);
		for (BOperation other : bOperations) {
			if (other.addFurtherUse(operation)) { // e.g. Act(1) \/ Act(2)
				return;
			}
		}
		bOperations.add(operation);
		generatedOperations.add(uniqueName);
	}

	public List<BOperation> getBOperations() {
		return bOperations;
	}
}
