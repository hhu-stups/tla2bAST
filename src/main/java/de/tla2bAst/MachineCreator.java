package de.tla2bAst;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.LinkedList;
import java.util.List;
import java.util.Map;
import java.util.Map.Entry;
import java.util.stream.Collectors;

import de.be4.classicalb.core.parser.node.*;
import de.be4.classicalb.core.parser.util.ASTBuilder;
import de.tla2b.analysis.BOperation;
import de.tla2b.analysis.PredicateVsExpression;
import de.tla2b.analysis.RecursiveDefinition;
import de.tla2b.analysis.SpecAnalyser;
import de.tla2b.analysis.TypeTable;
import de.tla2b.config.ConfigfileEvaluator;
import de.tla2b.config.TLCValueNode;
import de.tla2b.exceptions.NotImplementedException;
import de.tla2b.types.EnumType;
import de.tla2b.types.SetType;
import de.tla2b.types.TLAType;
import de.tla2b.util.DebugUtils;

import tla2sany.semantic.*;

import tlc2.value.ValueConstants;
import tlc2.value.impl.SetEnumValue;
import tlc2.value.impl.StringValue;
import tlc2.value.impl.Value;

import static de.be4.classicalb.core.parser.util.ASTBuilder.*;
import static tla2sany.semantic.ASTConstants.*;

/**
 * Creates the B machine: one method createXClause for each clause of the machine.
 * The formulas are translated by the {@link BAstCreator}.
 */
class MachineCreator {

	private final BAstCreator formulas;
	private final ModuleNode moduleNode;
	private final ConfigfileEvaluator conEval; // null if there is no config file
	private final SpecAnalyser specAnalyser;
	private final PredicateVsExpression predicateVsExpression;
	private final Map<Node, TLAType> types;
	private final List<OpDeclNode> bConstants;
	private final List<PMachineClause> machineClauseList = new ArrayList<>();

	MachineCreator(BAstCreator formulas, ModuleNode moduleNode, ConfigfileEvaluator conEval, SpecAnalyser specAnalyser,
			PredicateVsExpression predicateVsExpression, Map<Node, TLAType> types) {
		this.formulas = formulas;
		this.moduleNode = moduleNode;
		this.conEval = conEval;
		this.specAnalyser = specAnalyser;
		this.predicateVsExpression = predicateVsExpression;
		this.types = types;
		this.bConstants = conEval != null ? conEval.getbConstantList() : Arrays.asList(moduleNode.getConstantDecls());
	}

	Start createMachine() {
		createSetsClause();
		createDefinitionClause();
		createAbstractConstantsClause();
		createConstantsClause();
		createPropertyClause();
		createVariableClause();
		createInvariantClause();
		createInitClause();
		createOperationsClause();

		return new Start(new AAbstractMachineParseUnit(new AMachineMachineVariant(),
				new AMachineHeader(BAstCreator.createTIdentifierLiteral(formulas.getName(moduleNode)), new LinkedList<>()),
				machineClauseList), new EOF());
	}

	private void createSetsClause() {
		if (conEval == null || conEval.getEnumerationSet() == null || conEval.getEnumerationSet().isEmpty())
			return;

		List<EnumType> printed = new ArrayList<>();
		for (OpDeclNode con : moduleNode.getConstantDecls()) {
			TLAType type = formulas.getTypeTable().getType(con);

			EnumType e = null;
			if (type instanceof SetType && ((SetType) type).getSubType() instanceof EnumType) {
				e = (EnumType) ((SetType) type).getSubType();
			} else if (type instanceof EnumType) {
				e = (EnumType) type;
			}

			if (e != null && !printed.contains(e)) {
				printed.add(e);
			}
		}

		List<PSet> sets = new ArrayList<>();
		for (int i = 0; i < printed.size(); i++) {
			EnumType enumType = printed.get(i);
			enumType.id = i + 1;
			List<PExpression> elements = enumType.getValues().stream()
					.map(ASTBuilder::createIdentifier)
					.collect(Collectors.toList());
			sets.add(new AEnumeratedSetSet(((AIdentifierExpression) enumType.getBNode()).getIdentifier(), elements));
		}

		machineClauseList.add(new ASetsMachineClause(sets));
	}

	private void createDefinitionClause() {
		List<OpDefNode> bDefs = new ArrayList<>();
		for (OpDefNode def : moduleNode.getOpDefs()) {
			if (specAnalyser.getBDefinitions().contains(def) && formulas.isBDefinition(def)) {
				if (formulas.isConstantOverride(def)) {
					DebugUtils.printVeryVerboseMsg("Not creating B DEFINITION (in Override Table) " + def.getName() + " " + def);
					continue;
				}
				if (def.getOriginallyDefinedInModuleNode().getName().toString().equals("MC")
						&& !specAnalyser.getUsedDefinitions().contains(def)) {
					// don't skip MC definitions if they are used
					// TODO: check if this is correct (see invariant check for MC below)
					DebugUtils.printDebugMsg("Skipping MC definition: " + def.getName());
					continue;
				}
				//debugUtils.printVeryVerboseMsg("Creating B DEFINITION " + def.getName() + " " + def);

				bDefs.add(def);
			} else {
				DebugUtils.printVeryVerboseMsg("Not creating unused B DEFINITION for " + def.getName() + " " + def);
			}
		}

		List<PDefinition> defs = formulas.getBDefinitions().getDefinitionNames().stream()
				.map(formulas.getBDefinitions()::getDefinition).collect(Collectors.toList()); // add external functions
		TypeTable moduleTypes = formulas.getTypeTable();
		for (OpDefNode opDefNode : bDefs) {
			formulas.setTypeTable(moduleTypes.getDefinition(opDefNode));
			List<PExpression> params = Arrays.stream(opDefNode.getParams())
				.map(formulas::createIdentifierFromNode)
				.collect(Collectors.toList());
			PDefinition definition;
			if (predicateVsExpression.getDefinitionType(opDefNode) == PredicateVsExpression.DefinitionType.PREDICATE) {
				PPredicate pred = null;
				// special predicate definitions

				if (pred == null) {
					pred = formulas.visitExprNodePredicate(opDefNode.getBody());
					DebugUtils.printVeryVerboseMsg("Creating Predicate DEFINITION " + formulas.getName(opDefNode));
				} else {
					DebugUtils.printVeryVerboseMsg("Creating Predicate DEFINITION " + formulas.getName(opDefNode) + " (optimized)");
				}
				definition = new APredicateDefinitionDefinition(
					new TDefLiteralPredicate(formulas.getName(opDefNode)),
					params,
					pred
				);
			} else {
				PExpression expr = null;

				// special expression definitions
				if (opDefNode.isStandardModule()) {
					List<PExpression> paramAccess = Arrays.stream(opDefNode.getParams())
						.map(formulas::createIdentifierFromNodeWithoutPos)
						.collect(Collectors.toList());
					switch (formulas.getName(opDefNode)) {
						case ":>": {
							expr = formulas.createPositionedNode(createSetOfPExpression(createNestedCouple(Arrays.asList(paramAccess.get(0), paramAccess.get(1)))), opDefNode.getBody());
							break;
						}
						case "@@": {
							expr = formulas.createPositionedNode(new AOverwriteExpression(paramAccess.get(1), paramAccess.get(0)), opDefNode.getBody());
							break;
						}
					}
				}

				if (expr == null) {
					expr = formulas.visitExprNodeExpression(opDefNode.getBody());
					DebugUtils.printVeryVerboseMsg("Creating Expression DEFINITION " + formulas.getName(opDefNode));
				} else {
					DebugUtils.printVeryVerboseMsg("Creating Expression DEFINITION " + formulas.getName(opDefNode) + " (optimized)");
				}
				definition = new AExpressionDefinitionDefinition(
					new TIdentifierLiteral(formulas.getName(opDefNode)),
					params,
					expr
				);
			}
			PDefinition def = formulas.createPositionedNode(definition, opDefNode.getSource());
			formulas.getBDefinitions().addDefinition(def);
			defs.add(def);
		}
		formulas.setTypeTable(moduleTypes);

		if (!defs.isEmpty()) {
			machineClauseList.add(new ADefinitionsMachineClause(defs));
		}
	}

	private void createOperationsClause() {
		List<BOperation> bOperations = specAnalyser.getBOperations();
		if (bOperations == null || bOperations.isEmpty()) {
			return;
		}

		List<POperation> opList = new ArrayList<>();
		for (BOperation op : bOperations) {
			opList.add(formulas.createPositionedNode(op.getBOperation(formulas), op.getNode()));
		}

		machineClauseList.add(new AOperationsMachineClause(opList));
	}

	private void createInitClause() {
		OpDeclNode[] vars = moduleNode.getVariableDecls();
		if (vars.length == 0)
			return;
		List<PExpression> varList = Arrays.stream(vars).map(formulas::createIdentifierFromNode).collect(Collectors.toList());
		List<PPredicate> predList = specAnalyser.getInits().stream().map(formulas::visitExprNodePredicate).collect(Collectors.toList());
		if (predList.isEmpty()) {
			throw new IllegalStateException("Could not find a definition of Init.");
		}
		machineClauseList.add(new AInitialisationMachineClause(
				new ABecomesSuchSubstitution(varList,BAstCreator.createConjunction(predList))
		));
	}

	private void createVariableClause() {
		List<OpDeclNode> bVariables = Arrays.asList(moduleNode.getVariableDecls());
		if (!bVariables.isEmpty()) {
			List<PExpression> list = new ArrayList<>();
			for (OpDeclNode opDeclNode : bVariables) {
				AIdentifierExpression id = formulas.createPositionedNode(createIdentifier(formulas.getName(opDeclNode)), opDeclNode);
				list.add(id);
				types.put(id, formulas.getTypeTable().getType(opDeclNode));
			}
			machineClauseList.add(new AVariablesMachineClause(list));
		}
	}

	private void createAbstractConstantsClause() {
		List<PExpression> constantsList = new ArrayList<>();

		for (RecursiveDefinition recDef : specAnalyser.getRecursiveDefinitions()) {
			AIdentifierExpression id = formulas.createPositionedNode(createIdentifier(formulas.getName(recDef.getOpDefNode())),
				recDef.getOpDefNode());
			constantsList.add(id);
			types.put(id, formulas.getTypeTable().getType(recDef.getOpDefNode()));
		}

		for (OpDefNode recFunc : specAnalyser.getRecursiveFunctions()) {
			AIdentifierExpression id = new AIdentifierExpression(BAstCreator.createTIdentifierLiteral(formulas.getName(recFunc)));
			constantsList.add(id);
			types.put(id, formulas.getTypeTable().getType(recFunc));
		}

		if (!constantsList.isEmpty()) {
			machineClauseList.add(new AAbstractConstantsMachineClause(constantsList));
		}
	}

	private void createConstantsClause() {
		List<OpDeclNode> bConstants = conEval != null ? conEval.getbConstantList() : Arrays.asList(moduleNode.getConstantDecls());

		List<PExpression> constantsList = new ArrayList<>();
		for (OpDeclNode opDeclNode : bConstants) {
			AIdentifierExpression id = formulas.createPositionedNode(createIdentifier(formulas.getName(opDeclNode)), opDeclNode);
			constantsList.add(id);
			types.put(id, formulas.getTypeTable().getType(opDeclNode));
		}
		if (!constantsList.isEmpty()) {
			machineClauseList.add(new AConstantsMachineClause(constantsList));
		}
	}

	private void createPropertyClause() {
		List<PPredicate> propertiesList = new ArrayList<>();
		propertiesList.addAll(evalRecursiveDefinitions());
		propertiesList.addAll(evalRecursiveFunctions());
		for (OpDeclNode con : bConstants) {
			if (conEval != null && conEval.getConstantAssignments().containsKey(con) && bConstants.contains(con)) {
				TLCValueNode v = conEval.getConstantAssignments().get(con);
				TLAType t = v.getType();

				AEqualPredicate equal = new AEqualPredicate();
				equal.setLeft(formulas.createIdentifierFromNode(con));
				if (t instanceof SetType && ((SetType) t).getSubType() instanceof EnumType
						&& ((SetEnumValue) v.getValue()).elems.size() == ((EnumType) ((SetType) t).getSubType()).modelvalues.size()) {
					// isEnum = true
					equal.setRight(createIdentifier(((SetType) t).getSubType().toString()));
				} else {
					equal.setRight(createTLCValue(v.getValue()));
				}
				propertiesList.add(equal);
			} else {
				propertiesList.add(new AMemberPredicate(formulas.createIdentifierFromNode(con), formulas.getTypeTable().getType(con).getBNode()));
			}
		}

		if (conEval != null) {
			for (Entry<OpDeclNode, OpDefNode> entry : conEval.getConstantOverrides().entrySet()) {
				OpDeclNode con = entry.getKey();
				OpDefNode def = entry.getValue(); // generated def
				if (!formulas.isConstantOverride(def)) {
					continue;
				}
				try {
					OpApplNode opApplNode = (OpApplNode) def.getBody();
					if (opApplNode.getKind() == UserDefinedOpKind) {
						def = (OpDefNode) opApplNode.getOperator();
					}
				} catch (ClassCastException e) {
					// ignore
				}
				propertiesList.add(new AEqualPredicate(formulas.createIdentifierFromNode(con), formulas.visitExprNodeExpression(def.getBody())));
			}
		}

		AssumeNode[] assumes = moduleNode.getAssumptions();
		List<PPredicate> assertionList = new ArrayList<>();
		for (AssumeNode assumeNode : assumes) {
			ThmOrAssumpDefNode def = assumeNode.getDef();
			if (def != null) {
				assertionList.add(new ALabelPredicate(
						new TPragmaIdOrString(def.getName().toString()),
						formulas.createPositionedNode(visitAssumeNode(assumeNode), assumeNode)));
			} else {
				propertiesList.add(visitAssumeNode(assumeNode));
			}
		}
		if (!propertiesList.isEmpty()) {
			machineClauseList.add(new APropertiesMachineClause(BAstCreator.createConjunction(propertiesList)));
		}
		if (!assertionList.isEmpty()) {
			machineClauseList.add(new AAssertionsMachineClause(assertionList));
		}
	}

	private List<PPredicate> evalRecursiveFunctions() {
		List<PPredicate> propertiesList = new ArrayList<>();
		for (OpDefNode def : specAnalyser.getRecursiveFunctions()) {
			propertiesList.add(new AEqualPredicate(formulas.createIdentifierFromNode(def),
					formulas.visitExprNodeExpression(def.getBody())));
		}
		return propertiesList;
	}

	private List<PPredicate> evalRecursiveDefinitions() {
		// TODO: review this method
		List<PPredicate> propertiesList = new ArrayList<>();

		for (RecursiveDefinition recDef : specAnalyser.getRecursiveDefinitions()) {
			OpDefNode def = recDef.getOpDefNode();
			// TLAType t = getType(def);
			// OpApplNode ifThenElse = recDef.getIfThenElse();
			List<PExpression> paramList1 = new ArrayList<>();
			List<PPredicate> typeList = new ArrayList<>();
			// ArrayList<PExpression> paramList2 = new ArrayList<PExpression>();
			for (FormalParamNode p : def.getParams()) {
				paramList1.add(formulas.createIdentifierFromNode(p));
				// paramList2.add(formulas.createIdentifierFromNode(p.getName().toString()));
				typeList.add(new AEqualPredicate(formulas.createIdentifierFromNode(p), formulas.getTypeTable().getType(p).getBNode()));
			}
			ALambdaExpression lambda1 = new ALambdaExpression(
					paramList1,
					BAstCreator.createConjunction(typeList),
					formulas.visitExprNodeExpression(def.getBody())
			);
			// lambda1.setPredicate(visitExprOrOpArgNodePredicate(ifThenElse.getArgs()[0]));
			// lambda1.setExpression(visitExprOrOpArgNodeExpression(ifThenElse.getArgs()[1]));

			// ALambdaExpression lambda2 = new ALambdaExpression();
			// lambda2.setIdentifiers(paramList2);
			// ANegationPredicate not = new
			// ANegationPredicate(visitExprOrOpArgNodePredicate(ifThenElse.getArgs()[0]));
			// lambda2.setPredicate(not);
			// lambda2.setExpression(visitExprOrOpArgNodeExpression(ifThenElse.getArgs()[2]));
			// AUnionExpression union = new AUnionExpression(lambda1, lambda2);

			propertiesList.add(new AEqualPredicate(formulas.createIdentifierFromNode(def), lambda1));
		}

		return propertiesList;
	}

	private PExpression createTLCValue(Value tlcValue) {
		switch (tlcValue.getKind()) {
			case ValueConstants.INTVALUE:
				return createIntegerExpression(tlcValue.toString());
			case ValueConstants.REALVALUE:
				return createRealExpression(tlcValue.toString());
			case ValueConstants.SETENUMVALUE:
				return new ASetExtensionExpression(Arrays.stream(((SetEnumValue) tlcValue).elems.toArray())
						.map(this::createTLCValue).collect(Collectors.toList()));
			case ValueConstants.MODELVALUE:
				return createIdentifier(tlcValue.toString());
			case ValueConstants.STRINGVALUE:
				return createStringExpression(((StringValue) tlcValue).getVal().toString());
			default:
				throw new NotImplementedException("TLC value in configuration file: " + tlcValue.getClass());
		}
	}

	private void createInvariantClause() {
		List<PPredicate> predList = new ArrayList<>();
		for (OpDeclNode var : moduleNode.getVariableDecls()) {
			predList.add(new AMemberPredicate(formulas.createIdentifierFromNode(var), formulas.getTypeTable().getType(var).getBNode()));
		}

		for (OpDefNode def : specAnalyser.getInvariants()) {
			if (def.getOriginallyDefinedInModuleNode().getName().toString().equals("MC")) {
				predList.add(formulas.visitExprNodePredicate(def.getBody()));
			} else {
				if (predicateVsExpression.getDefinitionType(def) == PredicateVsExpression.DefinitionType.PREDICATE) {
					predList.add(new ADefinitionPredicate(new TDefLiteralPredicate(formulas.getName(def)), new LinkedList<>()));
				} else {
					ADefinitionExpression defExpr = new ADefinitionExpression(new TIdentifierLiteral(formulas.getName(def)), new LinkedList<>());
					predList.add(new AEqualPredicate(defExpr, new ABooleanTrueExpression()));
				}
			}
		}

		if (!predList.isEmpty()) {
			machineClauseList.add(new AInvariantMachineClause(BAstCreator.createConjunction(predList)));
		}
	}

	private PPredicate visitAssumeNode(AssumeNode assumeNode) {
		return formulas.visitExprNodePredicate(assumeNode.getAssume());
	}
}
