package de.tla2b.analysis;

import java.util.IdentityHashMap;
import java.util.Map;

import de.tla2b.types.AbstractHasFollowers;
import de.tla2b.types.TLAType;

import tla2sany.semantic.OpApplNode;
import tla2sany.semantic.OpDefNode;
import tla2sany.semantic.SemanticNode;

/**
 * The types of the nodes of the semantic tree. They are inferred by the {@link TypeChecker}.
 * <p>
 * Definitions are polymorphic. So there is a separate table for each call of a definition with parameters. It contains
 * the types of the nodes in the body of the definition for this call.
 */
public class TypeTable {

	private final TypeTable caller; // null for the types of the module
	private final Map<SemanticNode, Entry> entries = new IdentityHashMap<>();
	private final Map<SemanticNode, TypeTable> calls = new IdentityHashMap<>(); // also: definition -> types of its first call

	private TypeTable(TypeTable caller) {
		this.caller = caller;
	}

	public TypeTable() {
		this(null);
	}

	/**
	 * Creates a copy: new types in the copy do not change the original table.
	 */
	public static TypeTable copyOf(TypeTable other) {
		TypeTable copy = new TypeTable();
		other.entries.forEach((node, entry) -> {
			if (entry.type != null) {
				copy.setType(node, entry.type.cloneTLAType());
			}
		});
		copy.calls.putAll(other.calls);
		return copy;
	}

	private Entry getEntry(SemanticNode node) {
		return entries.computeIfAbsent(node, n -> new Entry());
	}

	public TLAType getType(SemanticNode node) {
		Entry entry = entries.get(node);
		if (entry != null) {
			return entry.type;
		}
		return caller == null ? null : caller.getType(node);
	}

	/**
	 * @return the type without considering the arguments of the current definition call; can be untyped
	 */
	public TLAType getGeneralType(SemanticNode node) {
		return caller == null ? getType(node) : caller.getGeneralType(node);
	}

	public void setType(SemanticNode node, TLAType type) {
		getEntry(node).type = type;
	}

	/**
	 * Creates the table for a call in the body of the current definition (or in the module).
	 */
	TypeTable addCall(OpApplNode call) {
		TypeTable table = new TypeTable(this);
		calls.put(call, table);
		return table;
	}

	/**
	 * @return the types for the body of the called definition
	 */
	public TypeTable getCall(OpApplNode call) {
		TypeTable table = calls.get(call);
		if (table != null) {
			return table;
		}
		// definitions without parameters have no own table
		return caller == null ? this : caller.getCall(call);
	}

	void addDefinition(OpDefNode def, TypeTable types) {
		calls.putIfAbsent(def, types);
	}

	/**
	 * @return the types that are used for the B definition: the types of the first call of the definition.
	 */
	public TypeTable getDefinition(OpDefNode def) {
		return caller == null ? calls.getOrDefault(def, this) : caller.getDefinition(def);
	}

	/**
	 * The entry of the node is updated if the given type is replaced by unification.
	 */
	void addFollower(SemanticNode node, AbstractHasFollowers type) {
		type.addFollower(getEntry(node));
	}

	public static final class Entry {
		private TLAType type;

		public void update(TLAType oldType, TLAType newType) {
			if (type == oldType) {
				type = newType;
				if (newType instanceof AbstractHasFollowers) {
					((AbstractHasFollowers) newType).addFollower(this);
				}
			}
		}
	}
}
