package de.tla2b.prettyprintb;

import org.junit.Test;

import static de.tla2b.util.TestUtil.compare;

public class ExtensibleRecordTest {

	@Test
	public void testRecord1() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "ASSUME [a |-> 1] = [b |-> TRUE, a |-> 4] \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "PROPERTIES rec(b:{}, a:{(TRUE,1)}) = rec(b:{(TRUE,TRUE)}, a:{(TRUE,4)}) \n"
			+ "END";
		compare(expected, module);
	}

	@Test
	public void testRecord2() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "ASSUME [a |-> 1] = [b |-> TRUE] \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "PROPERTIES rec(b:{}, a:{(TRUE,1)}) = rec(b:{(TRUE,TRUE)}, a:{}) \n"
			+ "END";
		compare(expected, module);
	}

	@Test
	public void testSelect() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "CONSTANTS k \n"
			+ "ASSUME k = [a |-> 1] /\\ k # [b |-> 1] /\\ k.a = 1 \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "CONSTANTS k \n"
			+ "PROPERTIES k : struct(b:POW(BOOL * INTEGER), a:POW(BOOL * INTEGER)) & ((k = rec(b:{}, a:{(TRUE,1)}) & k /= rec(b:{(TRUE,1)}, a:{})) & (k'a)(TRUE) = 1) \n"
			+ "END";
		compare(expected, module);
	}

	@Test
	public void testSelect2() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "ASSUME [a |-> 1].b = TRUE \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "PROPERTIES (rec(a:{(TRUE,1)}, b:{})'b)(TRUE) = TRUE \n"
			+ "END";
		compare(expected, module);
	}

	@Test
	public void testStructExpansion() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "ASSUME [a: {2}] = [a : {1}, b : BOOLEAN] \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "PROPERTIES struct(a:POW(BOOL * {2}), b:POW(BOOL * BOOL)) = struct(a:POW(BOOL * {1}), b:POW(BOOL * BOOL)) \n"
			+ "END";
		compare(expected, module);
	}

	@Test
	public void testRecExpansion2() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "CONSTANTS k \n"
			+ "ASSUME k = [a |-> 1] /\\ TRUE = k.b \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "CONSTANTS k \n"
			+ "PROPERTIES k : struct(a:POW(BOOL * INTEGER), b:POW(BOOL * BOOL)) & (k = rec(a:{(TRUE,1)}, b:{}) & TRUE = (k'b)(TRUE)) \n"
			+ "END";
		compare(expected, module);
	}


	@Test
	public void testRecordParameterIsNotExtensible() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "EXTENDS Naturals \n"
			+ "CONSTANTS k \n"
			+ "GetX(r) == r.x \n"
			+ "Sum(r) == r.x + r.y + r.z \n"
			+ "ASSUME k = [x |-> 1, y |-> 2, z |-> 3] /\\ GetX(k) = 1 /\\ Sum(k) = 6 \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "DEFINITIONS GetX(r) == r'x; Sum(r) == r'x + r'y + r'z \n"
			+ "CONSTANTS k \n"
			+ "PROPERTIES k : struct(x:INTEGER, y:INTEGER, z:INTEGER) & (k = rec(x:1, y:2, z:3) & GetX(k) = 1 & Sum(k) = 6) \n"
			+ "END";
		compare(expected, module);
	}

	@Test
	public void testDefinitionForExtensibleAndOtherRecords() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "CONSTANTS k \n"
			+ "Get(r) == r.a \n"
			+ "ASSUME k = {[a |-> 1], [a |-> 1, b |-> 2]} /\\ (\\A r \\in k : Get(r) = 1) /\\ Get([a |-> 5]) = 5 \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "DEFINITIONS Get(r) == r'a(TRUE) \n"
			+ "CONSTANTS k \n"
			+ "PROPERTIES k : POW(struct(a : POW(BOOL * INTEGER), b : POW(BOOL * INTEGER))) & (k = {rec(a : {(TRUE, 1)}, b : {}), rec(a : {(TRUE, 1)}, b : {(TRUE, 2)})} & !(r).(r : k => Get(r) = 1) & rec(a : 5)'a = 5) \n"
			+ "END";
		compare(expected, module);
	}

	@Test
	public void testExceptForExtensibleRecord() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "EXTENDS Naturals \n"
			+ "CONSTANTS k \n"
			+ "ASSUME k \\in {[a |-> 1], [a |-> 1, b |-> 2]} /\\ [k EXCEPT !.a = @ + 1] # k \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "CONSTANTS k \n"
			+ "PROPERTIES k : struct(a : POW(BOOL * INTEGER), b : POW(BOOL * INTEGER)) & (k : {rec(a : {(TRUE, 1)}, b : {}), rec(a : {(TRUE, 1)}, b : {(TRUE, 2)})} & rec(a : IF k'a = {} THEN {} ELSE {(TRUE, k'a(TRUE) + 1)} END, b : k'b) /= k) \n"
			+ "END";
		compare(expected, module);
	}
}
