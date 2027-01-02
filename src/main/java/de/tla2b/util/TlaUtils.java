package de.tla2b.util;

import de.tla2b.global.BBuiltInOPs;

import tla2sany.semantic.ASTConstants;
import tla2sany.semantic.AbortException;
import tla2sany.semantic.ExprOrOpArgNode;
import tla2sany.semantic.LetInNode;
import tla2sany.semantic.OpApplNode;
import tla2sany.semantic.OpArgNode;
import tla2sany.semantic.OpDeclNode;
import tla2sany.semantic.OpDefNode;
import tla2sany.semantic.SymbolNode;
import tla2sany.st.TreeNode;

import tlc2.tool.BuiltInOPs;
import tlc2.tool.ToolGlobals;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

public class TlaUtils {

	public static Map<String, OpDeclNode> getDeclarationsMap(OpDeclNode[] declNodes) {
		Map<String, OpDeclNode> decl = new HashMap<>();
		for (OpDeclNode con : declNodes) {
			decl.put(con.getName().toString(), con);
		}
		return decl;
	}

	public static Map<String, OpDefNode> getOpDefsMap(OpDefNode[] opDefNodes) {
		Map<String, OpDefNode> definitions = new HashMap<>();
		for (OpDefNode def : opDefNodes) {
			definitions.put(def.getName().toString(), def);
		}
		return definitions;
	}

	/**
	 * Collects the variables of the argument of an UNCHANGED expression, e.g. {@code UNCHANGED <<x, vars>>}
	 * with {@code vars == <<y, z>>} yields {@code [x, y, z]}. Definitions (without parameters) and nested tuples are resolved.
	 */
	public static List<OpDeclNode> getUnchangedVariables(ExprOrOpArgNode arg) {
		List<OpDeclNode> variables = new ArrayList<>();
		collectUnchangedVariables(arg, variables);
		return variables;
	}

	private static void collectUnchangedVariables(ExprOrOpArgNode arg, List<OpDeclNode> variables) {
		if (arg instanceof LetInNode) {
			collectUnchangedVariables(((LetInNode) arg).getBody(), variables);
			return;
		}
		if (arg instanceof OpApplNode) {
			OpApplNode n = (OpApplNode) arg;
			switch (n.getOperator().getKind()) {
				case ASTConstants.VariableDeclKind:
					if (!variables.contains((OpDeclNode) n.getOperator())) {
						variables.add((OpDeclNode) n.getOperator());
					}
					return;
				case ASTConstants.BuiltInKind:
					if (BuiltInOPs.getOpCode(n.getOperator().getName()) == ToolGlobals.OPCODE_tup) {
						for (ExprOrOpArgNode e : n.getArgs()) {
							collectUnchangedVariables(e, variables);
						}
						return;
					}
					break;
				case ASTConstants.UserDefinedOpKind: {
					OpDefNode def = (OpDefNode) n.getOperator();
					if (BBuiltInOPs.isBBuiltInOp(def)) {
						break;
					}
					if (def.getParams().length > 0) {
						// TODO: we do not support definitions with arguments yet
						throw new RuntimeException("Definition with parameters not supported for UNCHANGED: "
								+ def.getName() + " " + n.getLocation());
					}
					collectUnchangedVariables(def.getBody(), variables);
					return;
				}
			}
		}
		throw new RuntimeException("Cannot convert to list of UNCHANGED variables: " + arg + " " + arg.getLocation());
	}

	/**
	 * @return true for {@code {}}, definitions like {@code X == {}}, and products like {@code S \X {}}
	 */
	public static boolean isEmptySet(ExprOrOpArgNode expr) {
		if (!(expr instanceof OpApplNode)) {
			return false;
		}
		OpApplNode n = (OpApplNode) expr;
		switch (BuiltInOPs.getOpCode(n.getOperator().getName())) {
			case ToolGlobals.OPCODE_se: // SetEnumerate: {e1, ..., en}
				return n.getArgs().length == 0;
			case ToolGlobals.OPCODE_cp: // CartesianProd: S1 \X ... \X Sn
				return Arrays.stream(n.getArgs()).anyMatch(TlaUtils::isEmptySet);
			default: // definitions like X == {}, but not Nat == {} in Naturals
				return n.getOperator().getKind() == ASTConstants.UserDefinedOpKind && !BBuiltInOPs.isBBuiltInOp((OpDefNode) n.getOperator())
						&& isEmptySet(((OpDefNode) n.getOperator()).getBody());
		}
	}

	/**
	 * @return true for the operator of {@code LAMBDA x : e}, which is an anonymous definition
	 */
	public static boolean isLambda(SymbolNode operator) {
		return operator instanceof OpDefNode && operator.getName().toString().equals("LAMBDA");
	}

	public static OpApplNode createOpApplNode(SymbolNode operator, ExprOrOpArgNode[] args, TreeNode treeNode) {
		try {
			return new OpApplNode(operator, args, treeNode, null);
		} catch (AbortException e) {
			throw new RuntimeException("Error while creating OpApplNode: " + e);
		}
	}

	public static OpArgNode createOpArgNode(SymbolNode operator, TreeNode treeNode) {
		try {
			return new OpArgNode(operator, treeNode, null);
		} catch (AbortException e) {
			throw new RuntimeException("Error while creating OpArgNode: " + e);
		}
	}
}
