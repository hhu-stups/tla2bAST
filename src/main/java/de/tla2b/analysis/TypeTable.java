package de.tla2b.analysis;

import de.tla2b.global.TranslationGlobals;
import de.tla2b.types.TLAType;

import tla2sany.semantic.SemanticNode;

/**
 * The types of the nodes of the semantic tree. They are inferred by the {@link TypeChecker}.
 */
public class TypeTable {

	public TLAType getType(SemanticNode node) {
		return (TLAType) node.getToolObject(TranslationGlobals.TYPE_ID);
	}

	public void setType(SemanticNode node, TLAType type) {
		node.setToolObject(TranslationGlobals.TYPE_ID, type);
	}
}
