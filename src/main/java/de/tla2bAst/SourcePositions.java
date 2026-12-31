package de.tla2bAst;

import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Set;

import de.be4.classicalb.core.parser.analysis.prolog.NodeFileNumbers;
import de.be4.classicalb.core.parser.node.Node;
import de.hhu.stups.sablecc.patch.PositionedNode;
import de.hhu.stups.sablecc.patch.SourcePosition;

import tla2sany.semantic.SemanticNode;
import tla2sany.st.Location;

/**
 * Assigns the positions in the TLA+ files to the nodes of the B AST.
 */
class SourcePositions {

	private final Set<PositionedNode> nodes = new HashSet<>();
	private final NodeFileNumbers nodeFileNumbers = new NodeFileNumbers();
	private final List<String> filesOrderedById = new ArrayList<>();

	<T extends PositionedNode> T setPosition(T positionedNode, SemanticNode semanticNode) {
		Location location = semanticNode.getTreeNode().getLocation();
		positionedNode.setStartPos(new SourcePosition(location.beginLine(), location.beginColumn()));
		positionedNode.setEndPos(new SourcePosition(location.endLine(), location.endColumn()));
		nodes.add(positionedNode);
		String source = semanticNode.getLocation().source();
		int id = filesOrderedById.indexOf(source);
		if (id == -1) {
			id = filesOrderedById.size();
			filesOrderedById.add(source);
		}
		nodeFileNumbers.assignIdentifiers(id+1, (Node) positionedNode);
		return positionedNode;
	}

	Set<PositionedNode> getNodes() {
		return nodes;
	}

	NodeFileNumbers getNodeFileNumbers() {
		return nodeFileNumbers;
	}

	List<String> getFilesOrderedById() {
		return filesOrderedById;
	}
}
