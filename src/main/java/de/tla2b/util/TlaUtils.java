package de.tla2b.util;

import de.tla2b.global.BBuiltInOPs;

import tla2sany.semantic.ASTConstants;
import tla2sany.semantic.ExprOrOpArgNode;
import tla2sany.semantic.LetInNode;
import tla2sany.semantic.OpApplNode;
import tla2sany.semantic.OpDeclNode;
import tla2sany.semantic.OpDefNode;

import tlc2.tool.BuiltInOPs;
import tlc2.tool.ToolGlobals;

import java.util.ArrayList;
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
}
