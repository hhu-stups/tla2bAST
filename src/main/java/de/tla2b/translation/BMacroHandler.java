package de.tla2b.translation;

import java.util.Arrays;
import java.util.Collection;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.stream.Collectors;
import java.util.stream.Stream;

import de.tla2b.analysis.AbstractASTVisitor;
import de.tla2b.analysis.SpecAnalyser;
import de.tla2b.config.ConfigfileEvaluator;

import tla2sany.semantic.*;

import tlc2.tool.BuiltInOPs;

import static tlc2.tool.ToolGlobals.*;

/**
 * Renames quantified variables if necessary, because B definitions are macros.
 * For example, with {@code P(y) == \E z \in S : z = y} the call {@code P(z)} would be expanded to
 * {@code #(z).(z : S & z = z)}. Therefore, the z in the definition is renamed to z_1.
 */
public class BMacroHandler extends AbstractASTVisitor {

	private final Map<SymbolNode, String> renamingTable = new HashMap<>();

	public BMacroHandler(SpecAnalyser specAnalyser, ConfigfileEvaluator conEval) {
		ModuleNode moduleNode = specAnalyser.getModuleNode();
		Stream.of(moduleNode.getOpDefs(), moduleNode.getConstantDecls(), moduleNode.getVariableDecls())
				.flatMap(Arrays::stream)
				.forEach(symbol -> globalNames.add(symbol.getName().toString()));
		for (OpDefNode function : specAnalyser.getRecursiveFunctions()) { // translated to constants, also those of a LET
			String name = function.getName().toString();
			if (!Arrays.asList(moduleNode.getOpDefs()).contains(function)) {
				name = incName(name, Collections.emptySet());
				globalNames.add(name);
			}
			renamingTable.put(function, name);
			renamingTable.put(((OpApplNode) function.getBody()).getUnbdedQuantSymbols()[0], name); // used for the recursive call
		}
		List<OpDefNode> bDefs = Arrays.stream(moduleNode.getOpDefs())
				.filter(def -> specAnalyser.getUsedDefinitions().contains(def))
				.filter(def -> conEval == null || def.getArity() > 0 || !conEval.getConstantOverrides().containsValue(def))
				.collect(Collectors.toList());
		for (OpDefNode opDefNode : bDefs) {
			visitDefinition(opDefNode);
		}
		visitAssumptions(moduleNode.getAssumptions());
		// Init and Next are not in the used definitions if they are given by INIT and NEXT in the config file
		specAnalyser.getInits().forEach(this::visitGlobalExpression);
		if (specAnalyser.getNext() != null) {
			visitGlobalExpression(specAnalyser.getNext());
		}
	}

	public BMacroHandler() {
	}

	private Set<FormalParamNode> definitionParameters;
	private Set<FormalParamNode> localVariables;
	private final Map<FormalParamNode, Set<FormalParamNode>> parameterContext = new HashMap<>();

	@Override
	public void visitDefinition(OpDefNode def) {
		definitionParameters = new HashSet<>(Arrays.asList(def.getParams()));
		for (FormalParamNode param : definitionParameters) {
			parameterContext.put(param, new HashSet<>());
		}
		localVariables = new HashSet<>();

		visitExprNode(def.getBody());

		definitionParameters = null;
		localVariables = null;
	}

	// LET definitions are inlined, so their calls are expanded like macros, too
	@Override
	public void visitLocalDefinition(OpDefNode def) {
		List<FormalParamNode> params = Arrays.asList(def.getParams());
		params.forEach(param -> parameterContext.put(param, new HashSet<>()));
		definitionParameters.addAll(params);
		Set<FormalParamNode> outerVariables = new HashSet<>(localVariables);
		visitExprNode(def.getBody());
		params.forEach(param -> parameterContext.get(param).removeAll(outerVariables));
	}

	@Override
	public void visitAssumeNode(AssumeNode assumeNode) {
		visitGlobalExpression(assumeNode.getAssume());
	}

	private void visitGlobalExpression(ExprNode expr) {
		definitionParameters = new HashSet<>();
		localVariables = new HashSet<>();

		visitExprNode(expr);

		definitionParameters = null;
		localVariables = null;
	}

	@Override
	public void visitBuiltInNode(OpApplNode n) {
		switch (BuiltInOPs.getOpCode(n.getOperator().getName())) {
			case OPCODE_rfs:
			case OPCODE_nrfs:
			case OPCODE_fc: // Represents [x \in S |-> e]
			case OPCODE_be: // \E x \in S : P
			case OPCODE_bf: // \A x \in S : P
			case OPCODE_bc: // CHOOSE x \in S: P
			case OPCODE_sso: // $SubsetOf Represents {x \in S : P}
			case OPCODE_soa: { // $SetOfAll Represents {e : p1 \in S, p2,p3 \in S2}
				Set<FormalParamNode> set = new HashSet<>();
				for (FormalParamNode[] param : n.getBdedQuantSymbolLists()) {
					Collections.addAll(set, param);
				}
				localVariables.addAll(set);
				for (ExprNode exprNode : n.getBdedQuantBounds()) { // in
					visitExprNode(exprNode);
				}
				for (ExprOrOpArgNode argument : n.getArgs()) {
					visitExprOrOpArgNode(argument);
				}
				localVariables.removeAll(set);
				return;
			}
			case OPCODE_ue: // \E x : P
			case OPCODE_uf: // \A x : P
			case OPCODE_uc: { // CHOOSE x : P
				List<FormalParamNode> variables = Arrays.asList(n.getUnbdedQuantSymbols());
				localVariables.addAll(variables);
				super.visitBuiltInNode(n);
				localVariables.removeAll(variables);
				return;
			}
			default:
				super.visitBuiltInNode(n);
		}
	}

	private Set<String> getStringSet(Set<FormalParamNode> set) {
		return set.stream().map(s -> s.getName().toString()).collect(Collectors.toSet());
	}

	private Set<FormalParamNode> illegalParams;

	private void addToIllegalParams(Set<FormalParamNode> set) {
		if (illegalParams == null) {
			illegalParams = new HashSet<>();
		}
		illegalParams.addAll(set);
	}

	private Set<FormalParamNode> getContextOfParam(FormalParamNode param) {
		Set<FormalParamNode> set = parameterContext.get(param);
		if (set == null) {
			set = new HashSet<>();
		}
		return set;
	}

	public void visitUserDefinedNode(OpApplNode n) {
		OpDefNode operator = (OpDefNode) n.getOperator();
		FormalParamNode[] params = operator.getParams();

		ExprOrOpArgNode[] arguments = n.getArgs();
		for (int i = 0; i < arguments.length; i++) {
			Set<FormalParamNode> set = getContextOfParam(params[i]);
			addToIllegalParams(set);
			// a parameter used in the argument is also in the scope of the variables in the called definition
			Set<FormalParamNode> oldLocalVariables = localVariables;
			localVariables = new HashSet<>(localVariables);
			localVariables.addAll(set);
			visitExprOrOpArgNode(arguments[i]);
			localVariables = oldLocalVariables;
			illegalParams.removeAll(set);
		}
	}

	@Override
	public void visitFormalParamNode(OpApplNode n) {
		FormalParamNode param = (FormalParamNode) n.getOperator();
		if (definitionParameters.contains(param)) {
			parameterContext.get(param).addAll(localVariables);
		}

		hasSymbolAValidName(n);
	}

	public void visitConstantNode(OpApplNode n) {
		hasSymbolAValidName(n);
	}

	public void visitVariableNode(OpApplNode n) {
		hasSymbolAValidName(n);
	}

	private void hasSymbolAValidName(OpApplNode n) {
		SymbolNode symbol = n.getOperator();
		String symbolName = symbol.getName().toString();
		if (illegalParams != null) {
			for (FormalParamNode illegalParam : illegalParams) {
				if (symbolName.equals(illegalParam.getName().toString())) {
					Set<String> illgalNames = getStringSet(illegalParams);
					String newName = incName(symbolName, illgalNames);
					renamingTable.put(illegalParam, newName);
				}
			}
		}
	}

	final Set<String> globalNames = new HashSet<>();

	private Boolean existingName(String name) {
		return globalNames.contains(name);
	}

	public String incName(String name, Collection<String> tempSet) {
		String res = name;
		for (int i = 1; existingName(res) || tempSet.contains(res); i++) {
			res = name + "_" + i;
		}
		return res;
	}

	public boolean containsSymbolNode(SymbolNode s) {
		return renamingTable.containsKey(s);
	}

	public String getNewName(SymbolNode s) {
		return renamingTable.get(s);
	}

}
