package de.tla2b.analysis;

import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashSet;
import java.util.Set;

import de.be4.classicalb.core.parser.Definitions;
import de.be4.classicalb.core.parser.IDefinitions;
import de.be4.classicalb.core.parser.node.*;
import de.be4.classicalb.core.parser.util.ASTBuilder;
import de.tla2b.global.BBuiltIns;
import de.tla2b.global.BBuiltInOPs;

import tla2sany.semantic.*;

import tlc2.tool.BuiltInOPs;
import tlc2.tool.ToolGlobals;

public class UsedExternalFunctions extends AbstractASTVisitor {

	private static final String FDIV = "FDIV"; // used by the pretty printer for \\div

	private final Set<String> usedExternalFunctions = new HashSet<>();

	public static IDefinitions createDefinitions(SpecAnalyser specAnalyser) {
		UsedExternalFunctions externalFunctions = new UsedExternalFunctions(specAnalyser);
		IDefinitions definitions = new Definitions();
		if (externalFunctions.usedExternalFunctions.contains(ASTBuilder.CHOOSE)) {
			ASTBuilder.addChooseDefinition(definitions);
		}
		if (externalFunctions.usedExternalFunctions.contains(ASTBuilder.ASSERT_TRUE)) {
			ASTBuilder.addAssertTrueDefinition(definitions);
		}
		if (externalFunctions.usedExternalFunctions.contains(FDIV)) {
			addFlooredDivDefinition(definitions);
		}
		return definitions;
	}

	// same as in LibraryMath.def of ProB
	private static void addFlooredDivDefinition(IDefinitions definitions) {
		definitions.addDefinition(new AExpressionDefinitionDefinition(new TIdentifierLiteral(FDIV),
				Arrays.asList(ASTBuilder.createIdentifier("x"), ASTBuilder.createIdentifier("y")),
				new ADivExpression(ASTBuilder.createIdentifier("x"), ASTBuilder.createIdentifier("y"))),
				IDefinitions.Type.Expression);
		definitions.addDefinition(new AExpressionDefinitionDefinition(new TIdentifierLiteral("EXTERNAL_FUNCTION_" + FDIV),
				new ArrayList<>(),
				new ATotalFunctionExpression(
						new AMultOrCartExpression(new AIntegerSetExpression(), new AIntegerSetExpression()),
						new AIntegerSetExpression())),
				IDefinitions.Type.Expression);
	}

	private UsedExternalFunctions(SpecAnalyser specAnalyser) {
		visitAssumptions(specAnalyser.getModuleNode().getAssumptions());
		for (OpDefNode def : specAnalyser.getUsedDefinitions()) {
			visitDefinition(def);
		}
		// Init and Next are not in the used definitions if they are given by INIT and NEXT in the config file
		specAnalyser.getInits().forEach(this::visitExprNode);
		if (specAnalyser.getNext() != null) {
			visitExprNode(specAnalyser.getNext());
		}
	}

	@Override
	public void visitBuiltInNode(OpApplNode n) {
		switch (BuiltInOPs.getOpCode(n.getOperator().getName())) {
			case ToolGlobals.OPCODE_case:
			case ToolGlobals.OPCODE_uc:
			case ToolGlobals.OPCODE_bc: {
				usedExternalFunctions.add(ASTBuilder.CHOOSE);
			}
			default:
		}

		ExprNode[] in = n.getBdedQuantBounds();
		for (ExprNode exprNode : in) {
			visitExprNode(exprNode);
		}

		ExprOrOpArgNode[] arguments = n.getArgs();
		for (ExprOrOpArgNode exprOrOpArgNode : arguments) {
			// exprOrOpArgNode == null in case the OTHER construct
			if (exprOrOpArgNode != null) {
				visitExprOrOpArgNode(exprOrOpArgNode);
			}
		}
	}

	@Override
	public void visitBBuiltinsNode(OpApplNode n) {
		switch (BBuiltInOPs.getOpcode((OpDefNode) n.getOperator())) {
			case BBuiltIns.B_OPCODE_assert:
				usedExternalFunctions.add(ASTBuilder.ASSERT_TRUE);
				break;
			case BBuiltIns.B_OPCODE_div:
			case BBuiltIns.B_OPCODE_mod:
				usedExternalFunctions.add(FDIV);
				break;
			default:
		}

		for (ExprNode exprNode : n.getBdedQuantBounds()) {
			visitExprNode(exprNode);
		}

		ExprOrOpArgNode[] arguments = n.getArgs();
		for (ExprOrOpArgNode exprOrOpArgNode : arguments) {
			visitExprOrOpArgNode(exprOrOpArgNode);
		}
	}
}
