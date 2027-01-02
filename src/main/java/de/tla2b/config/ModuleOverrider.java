package de.tla2b.config;

import java.util.Map;

import de.tla2b.util.TlaUtils;

import tla2sany.semantic.*;

import static tla2sany.semantic.ASTConstants.*;

/**
 * Apply overrides specified in the configuration file.
 */
public class ModuleOverrider {

	private final ModuleNode moduleNode;
	private final ConfigfileEvaluator conEval;

	private ModuleOverrider(ModuleNode moduleNode, ConfigfileEvaluator conEval) {
		this.moduleNode = moduleNode;
		if (conEval == null) {
			throw new IllegalArgumentException("ConfigfileEvaluator cannot be null");
		}
		this.conEval = conEval;
	}

	public static void run(ModuleNode moduleNode, ConfigfileEvaluator conEval) {
		new ModuleOverrider(moduleNode, conEval).start();
	}

	private void start() {
		Map<OpDefNode, TLCValueNode> operatorAssignments = conEval.getOperatorAssignments();
		for (OpDefNode def : moduleNode.getOpDefs()) {
			if (operatorAssignments.containsKey(def)) {
				def.setBody(operatorAssignments.get(def));
			} else if (operatorAssignments.containsKey(def.getSource())) {
				def.setBody(operatorAssignments.get(def.getSource()));
			}
		}

		for (OpDefNode def : moduleNode.getOpDefs()) {
			visitDefinition(def);
		}

		AssumeNode[] assumes = moduleNode.getAssumptions();
		for (int i = 0; i < assumes.length; i++) {
			ExprNode res = visitExprNode(assumes[i].getAssume());
			if (res != null) {
				assumes[i] = new AssumeNode(assumes[i].stn, res, null, null);
			}
		}
	}

	private void visitDefinition(OpDefNode def) {
		ExprNode res = visitExprNode(def.getBody());
		if (res != null) {
			def.setBody(res);
		}
	}

	private ExprOrOpArgNode visitExprOrOpArgNode(ExprOrOpArgNode n) {
		if (n instanceof ExprNode) {
			return visitExprNode((ExprNode) n);
		}
		SymbolNode operator = ((OpArgNode) n).getOp();
		if (TlaUtils.isLambda(operator)) {
			visitDefinition((OpDefNode) operator);
		}
		SymbolNode newOperator = getOverride(operator);
		return newOperator == null ? null : TlaUtils.createOpArgNode(newOperator, n.getTreeNode());
	}

	/**
	 * @return the node replacing the given node, or null if the node itself is not replaced
	 */
	private ExprNode visitExprNode(ExprNode n) {
		switch (n.getKind()) {
			case OpApplKind:
				return visitOpApplNode((OpApplNode) n);
			case StringKind:
			case AtNodeKind: // @
			case NumeralKind:
			case DecimalKind:
				return null;
			case LetInKind: {
				LetInNode l = (LetInNode) n;
				for (OpDefNode let : l.getLets()) {
					visitDefinition(let);
				}

				ExprNode res = visitExprNode(l.getBody());
				if (res != null) {
					return new LetInNode(l.getTreeNode(), l.getLets(), new InstanceNode[0], res, l.context);
				}
				return null;
			}
		}
		return null;
	}

	private OpApplNode visitOpApplNode(OpApplNode n) {
		replaceArgs(n.getArgs()); // also if n itself is replaced, e.g. Foo(Foo(x))
		replaceArgs(n.getBdedQuantBounds());
		SymbolNode newOperator = getOverride(n.getOperator());
		return newOperator == null ? null : TlaUtils.createOpApplNode(newOperator, n.getArgs(), n.getTreeNode());
	}

	/**
	 * @return the operator to use instead of the given operator, or null if it is not overridden
	 */
	private SymbolNode getOverride(SymbolNode operator) {
		switch (operator.getKind()) {
			case ConstantDeclKind:
				return operator.getArity() > 0 ? conEval.getConstantOverrides().get(operator) : null;

			case UserDefinedOpKind: {
				// IF there are two override statements in the configuration file
				//(a: Add <- (Rule) Add2, b: R1!Add <- Add3)
				// TLC uses variant a) overriding the source definition
				Map<OpDefNode, OpDefNode> operatorOverrides = conEval.getOperatorOverrides();
				OpDefNode def = (OpDefNode) operator;
				return operatorOverrides.getOrDefault(def.getSource(), operatorOverrides.get(def));
			}

			default: // parameters are not global in the module, built-in operators can not be overridden
				return null; // TODO try to override variable
		}
	}

	private void replaceArgs(ExprOrOpArgNode[] args) {
		if (args != null) {
			for (int i = 0; i < args.length; i++) {
				if (args[i] != null) {
					ExprOrOpArgNode res = visitExprOrOpArgNode(args[i]);
					if (res != null) {
						args[i] = res;
					}
				}
			}
		}
	}

}
