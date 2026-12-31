package de.tla2b.analysis;

import java.util.HashMap;
import java.util.Map;

import de.tla2b.global.BBuiltInOPs;

import tla2sany.semantic.*;

import tlc2.tool.BuiltInOPs;

import static de.tla2b.global.BBuiltIns.*;
import static tla2sany.semantic.ASTConstants.*;
import static tlc2.tool.ToolGlobals.*;

/**
 * Decides for each definition if it is a predicate or an expression in B.
 * TLA+ does not distinguish them: a definition like {@code x = 1} can also be used as a Boolean value.
 */
public class PredicateVsExpression {

	private final Map<OpDefNode, DefinitionType> definitionsTypeMap = new HashMap<>();

	public enum DefinitionType {
		PREDICATE, EXPRESSION
	}

	public PredicateVsExpression(ModuleNode moduleNode) {
		for (OpDefNode def : moduleNode.getOpDefs()) {
			definitionsTypeMap.put(def, visitSemanticNode(def.getBody()));
		}
	}

	public DefinitionType getDefinitionType(OpDefNode def) {
		return definitionsTypeMap.get(def);
	}

	private DefinitionType visitSemanticNode(SemanticNode s) {
		switch (s.getKind()) {
			case OpApplKind:
				return visitOpApplNode((OpApplNode) s);

			case LetInKind: {
				LetInNode letInNode = (LetInNode) s;
				for (OpDefNode let : letInNode.getLets()) {
					definitionsTypeMap.put(let, visitSemanticNode(let.getBody()));
				}
				return visitSemanticNode(letInNode.getBody());
			}
		}
		return DefinitionType.EXPRESSION;
	}

	private DefinitionType visitOpApplNode(OpApplNode opApplNode) {
		int kind = opApplNode.getOperator().getKind();

		if (kind == BuiltInKind) {
			switch (BuiltInOPs.getOpCode(opApplNode.getOperator().getName())) {
				case OPCODE_eq: // =
				case OPCODE_noteq: // /=
				case OPCODE_cl: // $ConjList
				case OPCODE_land: // \land
				case OPCODE_dl: // $DisjList
				case OPCODE_lor: // \/
				case OPCODE_equiv: // \equiv
				case OPCODE_implies: // =>
				case OPCODE_neg: // \neg
				case OPCODE_lnot: // ~ / \lnot
				case OPCODE_be: // \E x \in S : P
				case OPCODE_bf: // \A x \in S : P
				case OPCODE_ue: // \E x : P
				case OPCODE_uf: // \A x : P
				case OPCODE_in: // \in
				case OPCODE_notin: // \notin
				case OPCODE_subseteq: // \subseteq {1,2} <: {1,2,3}
				case OPCODE_unchanged:
				case OPCODE_sa: // [A]_v
				case OPCODE_aa: // <<A>>_v
					return DefinitionType.PREDICATE;

				case OPCODE_ite: // IF THEN ELSE
					return visitSemanticNode(opApplNode.getArgs()[1]);

				case OPCODE_case: { // CASE p1 -> e1 [] p2 -> e2
					OpApplNode pair = (OpApplNode) opApplNode.getArgs()[0];
					return visitSemanticNode(pair.getArgs()[1]);
				}
			}
		} else if (kind == UserDefinedOpKind) {
			return visitUserdefinedOp(opApplNode);
		}
		return DefinitionType.EXPRESSION;
	}

	private DefinitionType visitUserdefinedOp(OpApplNode s) {
		OpDefNode def = (OpDefNode) s.getOperator();
		if (BBuiltInOPs.isBBuiltInOp(def)) {
			switch (BBuiltInOPs.getOpcode(def.getName())) {
				case B_OPCODE_lt: // <
				case B_OPCODE_gt: // >
				case B_OPCODE_leq: // <=
				case B_OPCODE_geq: // >=
				case B_OPCODE_finite:
				case B_OPCODE_assert:
					return DefinitionType.PREDICATE;
				default:
					return DefinitionType.EXPRESSION;
			}
		}
		return getDefinitionType(def);
	}
}
