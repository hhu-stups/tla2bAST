package de.tla2b.analysis;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedList;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.stream.Collectors;

import de.be4.classicalb.core.parser.node.*;
import de.be4.classicalb.core.parser.util.ASTBuilder;
import de.tla2b.global.BBuiltInOPs;
import de.tla2b.util.TlaUtils;
import de.tla2bAst.BAstCreator;

import tla2sany.semantic.*;

import tlc2.tool.BuiltInOPs;

import static tla2sany.semantic.ASTConstants.*;
import static tlc2.tool.ToolGlobals.*;

public class BOperation {
	private final String name;
	private final OpApplNode node;
	private final List<OpApplNode> existQuans;
	private final List<FormalParamNode> formalParams = new ArrayList<>();
	private final List<OpDeclNode> unchangedVariables = new ArrayList<>();
	private final List<ExprOrOpArgNode> guards = new ArrayList<>();
	private final List<ExprOrOpArgNode> beforeAfterPredicates = new ArrayList<>();
	private final Map<OpDeclNode, ExprOrOpArgNode> assignments = new LinkedHashMap<>();
	private final List<OpDeclNode> anyVariables = new ArrayList<>();
	private final List<OpApplNode> definitionCalls;
	private final int numberOfCallerQuans;
	private final boolean hasDefinitionParams;
	private final List<BOperation> furtherUses = new ArrayList<>();
	// the same action with other arguments, e.g. Act(1) \/ Act(2)

	/**
	 * @param numberOfCallerQuans number of the first quantifiers in existQuans which are outside of the innermost definition call
	 * @param definitionCalls     calls of definitions (outermost first) leading to this action
	 */
	public BOperation(String name, OpApplNode n, List<OpApplNode> existQuans, int numberOfCallerQuans, List<OpApplNode> definitionCalls, SpecAnalyser specAnalyser) {
		this.name = name;
		this.node = n;
		this.existQuans = existQuans;
		this.definitionCalls = definitionCalls;
		OpDeclNode[] variableDecls = specAnalyser.getModuleNode().getVariableDecls();

		// eval params
		// arguments are inlined for LET definitions (they can use variables of the caller) and if an argument is primed
		this.hasDefinitionParams = !definitionCalls.isEmpty()
				&& Arrays.asList(specAnalyser.getModuleNode().getOpDefs()).contains(getDefinition())
				&& definitionCalls.stream().flatMap(call -> Arrays.stream(call.getArgs()))
						.noneMatch(arg -> arg.levelCheck(1) && arg.getLevel() == 2);
		this.numberOfCallerQuans = hasDefinitionParams ? numberOfCallerQuans : 0;
		if (hasDefinitionParams) {
			Collections.addAll(formalParams, getDefinition().getParams());
		}
		formalParams.addAll(getVariables(existQuans.subList(this.numberOfCallerQuans, existQuans.size())));
		// DebugUtils.printDebugMsg("Constructing B Operation for TLA+ action: " + name);
		findUnchangedVariablesInSemanticNode(node);
		// System.out.println(" UNCHANGED = " + unchangedVariables.toString());
		separateGuardsAndBeforeAfterPredicates(node);
		findAssignments(variableDecls);
	}

	private OpDefNode getDefinition() {
		return (OpDefNode) definitionCalls.get(definitionCalls.size() - 1).getOperator();
	}

	private static List<FormalParamNode> getVariables(List<OpApplNode> quantifiers) {
		return quantifiers.stream()
				.flatMap(quantifier -> Arrays.stream(quantifier.getBdedQuantSymbolLists()))
				.flatMap(Arrays::stream)
				.collect(Collectors.toList());
	}

	private static PSubstitution createAssignSubstitution(List<PExpression> lhsAssignment, List<PExpression> rhsAssignment) {
		if (lhsAssignment.isEmpty() && rhsAssignment.isEmpty()) {
			return new ASkipSubstitution();
		} else {
			if (lhsAssignment.size() != rhsAssignment.size()) {
				throw new IllegalArgumentException("Substitution LHS and RHS cannot have different number of elements: " + lhsAssignment.size() + " != " + rhsAssignment.size());
			}
			return new AAssignSubstitution(lhsAssignment, rhsAssignment);
		}
	}

	/**
	 * @return false if it is a different action or if the operations have different parameters
	 */
	public boolean addFurtherUse(BOperation use) {
		return node == use.node && hasDefinitionParams && use.hasDefinitionParams && furtherUses.add(use);
	}

	/**
	 * If there are further uses of this action, the operation is a choice between all uses.
	 */
	public AOperation getBOperation(BAstCreator bASTCreator) {
		AOperation operation = translateUse(bASTCreator);
		if (!furtherUses.isEmpty()) {
			List<PSubstitution> choices = new ArrayList<>();
			choices.add(operation.getOperationBody());
			for (BOperation use : furtherUses) {
				choices.add(new AChoiceOrSubstitution(use.translateUse(bASTCreator).getOperationBody()));
			}
			operation.setOperationBody(new AChoiceSubstitution(choices));
		}
		return operation;
	}

	private AOperation translateUse(BAstCreator bASTCreator) {
		bASTCreator.setUnchangedVariablesNames(this.getUnchangedVariables());
		Map<FormalParamNode, BAstCreator.ParamSubstitution> arguments = BAstCreator.createSubstitutionEnvironment(definitionCalls);
		bASTCreator.setParamSubstitutions(arguments);
		TypeTable moduleTypes = bASTCreator.getTypeTable();
		for (OpApplNode call : definitionCalls) {
			bASTCreator.setTypeTable(bASTCreator.getTypeTable().getCall(call));
		}
		try {
			return createBOperation(bASTCreator, arguments);
		} finally {
			bASTCreator.setParamSubstitutions(new HashMap<>());
			bASTCreator.setTypeTable(moduleTypes);
			bASTCreator.setOperationNames(new HashMap<>());
		}
	}

	/**
	 * Translates the call of the action, e.g. {@code \E a \in S, b \in T : Op(a, b+1)} with {@code Op(x, y) == ...}
	 * is translated to {@code #(b).(x : S & b : T & y = b+1)}.
	 */
	private List<PPredicate> createCallPredicates(BAstCreator bASTCreator, Map<FormalParamNode, BAstCreator.ParamSubstitution> arguments) {
		List<OpApplNode> callerQuans = existQuans.subList(0, numberOfCallerQuans);
		List<FormalParamNode> callerVariables = getVariables(callerQuans);
		Map<FormalParamNode, ExprOrOpArgNode> equations = new LinkedHashMap<>();
		Map<FormalParamNode, String> names = new HashMap<>();
		formalParams.forEach(param -> names.put(param, param.getName().toString()));

		for (FormalParamNode param : getDefinition().getParams()) {
			ExprOrOpArgNode arg = arguments.remove(param).getArgument();
			if (arg instanceof OpApplNode && callerVariables.remove(((OpApplNode) arg).getOperator())) {
				// the argument is just a variable of the caller: use the parameter instead of the variable
				names.put((FormalParamNode) ((OpApplNode) arg).getOperator(), names.get(param));
			} else {
				equations.put(param, arg);
			}
		}
		callerVariables.forEach(variable -> names.put(variable, bASTCreator.createUnusedName(variable, names.values())));
		bASTCreator.setOperationNames(names);

		List<PPredicate> predicates = callerQuans.stream().map(bASTCreator::visitBoundsOfLocalVariables).collect(Collectors.toList());
		equations.forEach((param, arg) -> predicates.add(new AEqualPredicate(
				bASTCreator.createIdentifierFromNode(param), bASTCreator.visitExprOrOpArgNodeExpression(arg))));
		return callerVariables.isEmpty() ? predicates : Collections.singletonList(new AExistsPredicate(
				callerVariables.stream().map(bASTCreator::createIdentifierFromNode).collect(Collectors.toList()),
				BAstCreator.createConjunction(predicates)));
	}

	private AOperation createBOperation(BAstCreator bASTCreator, Map<FormalParamNode, BAstCreator.ParamSubstitution> arguments) {

		List<PPredicate> whereList = new ArrayList<>();
		if (hasDefinitionParams) {
			whereList.addAll(createCallPredicates(bASTCreator, arguments));
		}
		for (OpApplNode o : existQuans.subList(numberOfCallerQuans, existQuans.size())) {
			whereList.add(bASTCreator.visitBoundsOfLocalVariables(o));
		}
		for (ExprOrOpArgNode g : guards) {
			whereList.add(bASTCreator.visitExprOrOpArgNodePredicate(g));
		}

		List<PExpression> lhsAssignment = new ArrayList<>();
		List<PExpression> rhsAssignment = new ArrayList<>();
		assignments.forEach((id, assignExpr) -> {
			lhsAssignment.add(bASTCreator.createIdentifierFromNode(id));
			rhsAssignment.add(bASTCreator.visitExprOrOpArgNodeExpression(assignExpr));
		});

		PSubstitution operationBody;
		if (!anyVariables.isEmpty()) { // ANY x_n WHERE P THEN A END
			List<PExpression> anyParams = new ArrayList<>();
			for (OpDeclNode var : anyVariables) {
				AIdentifierExpression nextName = ASTBuilder.createIdentifier(var.getName().toString() + "_n");
				anyParams.add(nextName);
				whereList.add(new AMemberPredicate(nextName.clone(), bASTCreator.getTypeTable().getType(var).getBNode()));
				lhsAssignment.add(bASTCreator.createIdentifierFromNode(var));
				rhsAssignment.add(nextName.clone());
			}
			whereList.addAll(createBeforeAfterPredicates(bASTCreator));
			operationBody = new AAnySubstitution(anyParams, BAstCreator.createConjunction(whereList), createAssignSubstitution(lhsAssignment, rhsAssignment));
		} else if (!whereList.isEmpty() || beforeAfterPredicates.stream().anyMatch(e -> !isUnchanged(e))) { // SELECT P THEN A END
			whereList.addAll(createBeforeAfterPredicates(bASTCreator));
			operationBody = new ASelectSubstitution(BAstCreator.createConjunction(whereList), createAssignSubstitution(lhsAssignment, rhsAssignment), new ArrayList<>(), null);
		} else { // BEGIN A END
			operationBody = createAssignSubstitution(lhsAssignment, rhsAssignment);
		}

		return new AOperation(new LinkedList<>(),
				bASTCreator.createPositionedTIdentifierLiteral(name, getNode()),
				this.getFormalParams().stream().map(bASTCreator::createIdentifierFromNode).collect(Collectors.toList()),
				operationBody
		);
	}

	private static boolean isUnchanged(ExprOrOpArgNode e) {
		return e instanceof OpApplNode && ((OpApplNode) e).getOperator().getKind() == BuiltInKind
				&& BuiltInOPs.getOpCode(((OpApplNode) e).getOperator().getName()) == OPCODE_unchanged;
	}

	private List<PPredicate> createBeforeAfterPredicates(BAstCreator bAstCreator) {
		List<PPredicate> predicates = new ArrayList<>();
		for (ExprOrOpArgNode e : beforeAfterPredicates) {
			if (isUnchanged(e) && new HashSet<>(unchangedVariables).containsAll(TlaUtils.getUnchangedVariables(((OpApplNode) e).getArgs()[0]))) {
				// variables are not modified by the operation (and are no parameters of the ANY substitution)
				continue;
			}
			if (e instanceof OpApplNode && ((OpApplNode) e).getOperator().getKind() == UserDefinedOpKind
					&& !BBuiltInOPs.isBBuiltInOp((OpDefNode) ((OpApplNode) e).getOperator())) {
				// action definitions are inlined (they are no B definitions)
				predicates.add(bAstCreator.visitInlinedDefinitionPredicate((OpApplNode) e));
			} else {
				predicates.add(bAstCreator.visitExprOrOpArgNodePredicate(e));
			}
		}
		return predicates;
	}

	private void findAssignments(OpDeclNode[] variableDecls) {
		PrimedVariablesFinder primedVariablesFinder = new PrimedVariablesFinder(beforeAfterPredicates);
		for (ExprOrOpArgNode node : new ArrayList<>(beforeAfterPredicates)) {
			if (node instanceof OpApplNode) {
				OpApplNode opApplNode = (OpApplNode) node;
				if (opApplNode.getOperator().getKind() == BuiltInKind
						&& BuiltInOPs.getOpCode(opApplNode.getOperator().getName()) == OPCODE_eq) {
					ExprOrOpArgNode arg1 = opApplNode.getArgs()[0]; // we have equality arg1 = RHS
					try {
						OpApplNode primeAppl = (OpApplNode) arg1;
						if (BuiltInOPs.getOpCode(primeAppl.getOperator().getName()) == OPCODE_prime) {
							OpDeclNode var = (OpDeclNode) ((OpApplNode) primeAppl.getArgs()[0]).getOperator(); // var is first arg of prime
							// we have equality var' = RHS
							if (!primedVariablesFinder.getTwiceUsedVariables().contains(var)) {
								// var' is only used once in all before after predicates
								// meaning we do not need it as parameter of the ANY
								// and can add an assignment var := RHS
								assignments.put(var, opApplNode.getArgs()[1]); // RHS of assignment
								beforeAfterPredicates.remove(node);
								// System.out.println("Detected assignment " + var.getName().toString() + "' = <RHS>");
							}
						}
					} catch (ClassCastException e) {
					}
				}
			}
		}
		anyVariables.clear();
		Collections.addAll(anyVariables, variableDecls);

		// for (SymbolNode symbol : primedVariablesFinder.getAllVariables()) {
		// anyVariables.add((OpDeclNode) symbol);
		// }
		anyVariables.removeAll(assignments.keySet());
		// unchanged variables still referenced primed in remaining before-after predicates must stay ANY parameters
		Set<SymbolNode> stillPrimed = new PrimedVariablesFinder(beforeAfterPredicates).getAllVariables();
		unchangedVariables.removeIf(stillPrimed::contains);
		anyVariables.removeAll(unchangedVariables);
	}

	private void separateGuardsAndBeforeAfterPredicates(ExprOrOpArgNode node) {
		node.levelCheck(1); // copied nodes (INSTANCE) and overridden operators have no level yet
		if (node instanceof OpApplNode) {
			OpApplNode opApplNode = (OpApplNode) node;
			if (opApplNode.getOperator().getKind() == BuiltInKind) {
				switch (BuiltInOPs.getOpCode(opApplNode.getOperator().getName())) {
					case OPCODE_land: // \land (getArgs has 2 args)
					case OPCODE_cl: // $ConjList
						Arrays.stream(opApplNode.getArgs()).forEach(this::separateGuardsAndBeforeAfterPredicates);
						return;
					default:
						(opApplNode.level < 2 ? guards : beforeAfterPredicates).add(node);
						// guards: should we check if nonLeibnizParams is empty?
						return;
				}
			}
		}
		(node.level < 2 ? guards : beforeAfterPredicates).add(node); // level = 2 means action predicate
	}

	private void findUnchangedVariablesInSemanticNode(SemanticNode node) {
		switch (node.getKind()) {
			case OpApplKind:
				findUnchangedVariablesInOpApplNode((OpApplNode) node);
				return;
			case LetInKind:
				findUnchangedVariablesInSemanticNode(((LetInNode) node).getBody());
				return;
			case SubstInKind:
				findUnchangedVariablesInSemanticNode(((SubstInNode) node).getBody());
		}
	}

	private void findUnchangedVariablesInOpApplNode(OpApplNode n) {
		int kind = n.getOperator().getKind();
		if (kind == UserDefinedOpKind && !BBuiltInOPs.isBBuiltInOp((OpDefNode) n.getOperator())) {
			findUnchangedVariablesInSemanticNode(((OpDefNode) n.getOperator()).getBody());
		} else if (kind == BuiltInKind) {
			switch (BuiltInOPs.getOpCode(n.getOperator().getName())) {
				case OPCODE_land: // \land
				case OPCODE_cl: // $ConjList
					Arrays.stream(n.getArgs()).forEach(this::findUnchangedVariablesInSemanticNode);
					return;
				case OPCODE_unchanged:
					for (OpDeclNode var : TlaUtils.getUnchangedVariables(n.getArgs()[0])) {
						if (!unchangedVariables.contains(var)) {
							unchangedVariables.add(var);
						}
					}
			}
		}
	}

	public SymbolNode getSymbolNode() {
		if (node != null && node.getOperator().getKind() == UserDefinedOpKind) {
			return node.getOperator();
		}
		return null;
	}

	public String getName() {
		return name;
	}

	public ExprNode getNode() {
		return node;
	}

	public List<OpApplNode> getExistQuans() {
		List<OpApplNode> result = new ArrayList<>(existQuans);
		furtherUses.forEach(use -> result.addAll(use.existQuans));
		return result;
	}

	public List<OpApplNode> getDefinitionCalls() {
		List<OpApplNode> result = new ArrayList<>(definitionCalls);
		furtherUses.forEach(use -> result.addAll(use.definitionCalls));
		return result;
	}

	public List<String> getOpParams() {
		return formalParams.stream().map(f -> f.getName().toString()).collect(Collectors.toList());
	}

	public List<FormalParamNode> getFormalParams() {
		return formalParams;
	}

	public List<String> getUnchangedVariables() {
		return unchangedVariables.stream().map(u -> u.getName().toString()).collect(Collectors.toList());
	}
}

class PrimedVariablesFinder extends AbstractASTVisitor {
	private final Set<SymbolNode> all;
	private final Set<SymbolNode> twiceUsedVariables;
	private final Set<SymbolNode> visitedDefinitions = new HashSet<>();

	public PrimedVariablesFinder(List<ExprOrOpArgNode> list) {
		this.all = new HashSet<>();
		this.twiceUsedVariables = new HashSet<>();
		list.forEach(this::visitExprOrOpArgNode); // findPrimedVariables
	}

	public void visitBuiltInNode(OpApplNode n) {
		int opcode = BuiltInOPs.getOpCode(n.getOperator().getName());
		if (opcode == OPCODE_prime && n.getArgs()[0] instanceof OpApplNode) {
			SymbolNode var = ((OpApplNode) n.getArgs()[0]).getOperator();
			if (!all.add(var)) {
				twiceUsedVariables.add(var);
			}
		} else if (opcode == OPCODE_sa || opcode == OPCODE_aa) { // [A]_v and <<A>>_v contain v'
			for (OpDeclNode var : TlaUtils.getUnchangedVariables(n.getArgs()[1])) {
				if (!all.add(var)) {
					twiceUsedVariables.add(var);
				}
			}
		}
		super.visitBuiltInNode(n);
	}

	@Override
	public void visitUserDefinedNode(OpApplNode n) {
		super.visitUserDefinedNode(n);
		if (visitedDefinitions.add(n.getOperator())) { // definitions can be recursive
			visitExprNode(((OpDefNode) n.getOperator()).getBody());
		}
	}

	public Set<SymbolNode> getTwiceUsedVariables() {
		return this.twiceUsedVariables;
	}

	public Set<SymbolNode> getAllVariables() {
		return this.all;
	}
}
