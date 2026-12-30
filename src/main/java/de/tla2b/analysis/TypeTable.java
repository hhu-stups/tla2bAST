package de.tla2b.analysis;

import java.util.IdentityHashMap;
import java.util.Map;

import de.tla2b.types.AbstractHasFollowers;
import de.tla2b.types.TLAType;

import tla2sany.semantic.SemanticNode;

/**
 * The types of the nodes of the semantic tree. They are inferred by the {@link TypeChecker}.
 */
public class TypeTable {

	private final Map<SemanticNode, Entry> entries = new IdentityHashMap<>();

	public TypeTable() {
	}

	/**
	 * Creates a copy: new types in the copy do not change the original table.
	 */
	public TypeTable(TypeTable other) {
		other.entries.forEach((node, entry) -> {
			getEntry(node).type = copy(entry.type);
			getEntry(node).temporaryType = copy(entry.temporaryType);
		});
	}

	private static TLAType copy(TLAType type) {
		return type == null ? null : type.cloneTLAType();
	}

	private Entry getEntry(SemanticNode node) {
		return entries.computeIfAbsent(node, n -> new Entry());
	}

	public TLAType getType(SemanticNode node) {
		Entry entry = entries.get(node);
		return entry == null ? null : entry.type;
	}

	public void setType(SemanticNode node, TLAType type) {
		getEntry(node).type = type;
	}

	TLAType getTemporaryType(SemanticNode node) {
		Entry entry = entries.get(node);
		return entry == null ? null : entry.temporaryType;
	}

	void setTemporaryType(SemanticNode node, TLAType type) {
		getEntry(node).temporaryType = type;
	}

	/**
	 * The entry of the node is updated if the given type is replaced by unification.
	 */
	void addFollower(SemanticNode node, AbstractHasFollowers type) {
		type.addFollower(getEntry(node));
	}

	public static final class Entry {
		private TLAType type;
		private TLAType temporaryType; // see TypeChecker

		public void update(TLAType oldType, TLAType newType) {
			if (type == oldType) {
				type = newType;
				follow(newType);
			}
			if (temporaryType == oldType) {
				temporaryType = newType;
				follow(newType);
			}
		}

		private void follow(TLAType newType) {
			if (newType instanceof AbstractHasFollowers) {
				((AbstractHasFollowers) newType).addFollower(this);
			}
		}
	}
}
