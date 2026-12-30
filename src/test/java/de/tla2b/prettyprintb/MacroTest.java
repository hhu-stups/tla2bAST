package de.tla2b.prettyprintb;

import org.junit.Test;

import static de.tla2b.util.TestUtil.compare;

public class MacroTest {


	@Test
	public void testRenaming1() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "def(y) == \\A x \\in {1}: y = 3 \n"
			+ "ASSUME \\E x \\in {3}: def(x) \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "DEFINITIONS def(y) == !(x_1).(x_1 : {1} => y = 3); "
			+ "PROPERTIES #(x).(x : {3} & def(x)) \n" + "END";
		compare(expected, module);
	}

	@Test
	public void testRenaming2() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "EXTENDS Naturals \n"
			+ "def(y) == \\A x \\in {1}: y = 3 \n"
			+ "ASSUME \\E x \\in {2}: def(x+1) \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "DEFINITIONS def(y) == !(x_1).(x_1 : {1} => y = 3); "
			+ "PROPERTIES #(x).(x : {2} & def(x+1)) \n" + "END";
		compare(expected, module);
	}

	@Test
	public void testRenaming3() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "EXTENDS Naturals \n"
			+ "foo(a) == a \n"
			+ "def(y) == \\A x \\in {1}: y = 3 \n"
			+ "ASSUME \\E x \\in {2}: foo(def(x)) \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "DEFINITIONS foo(a) == a; \n"
			+ "def(y) == !(x_1).(x_1 : {1} => y = 3) \n"
			+ "PROPERTIES #(x).(x : {2} & foo(bool(def(x))) = TRUE) \n" + "END";
		compare(expected, module);
	}

	@Test
	public void testRenaming4() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "EXTENDS Naturals \n"
			+ "def(y) == \\A x \\in {1}: y = 3 \n"
			+ "foo == \\E x \\in {2}: def(x) \n"
			+ "ASSUME foo \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "DEFINITIONS \n"
			+ "def(y) == !(x_1).(x_1 : {1} => y = 3); \n"
			+ "foo == #(x).(x : {2} & def(x)); \n"
			+ "PROPERTIES foo \n" + "END";
		compare(expected, module);
	}

	@Test
	public void testRenaming5() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "EXTENDS Naturals \n"
			+ "def(y) == \\A x \\in {1}: y = 3 \n"
			+ "foo(x) == def(x) \n"
			+ "ASSUME \\E x \\in {2}: foo(x) \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "DEFINITIONS \n"
			+ "def(y) == !(x_1).(x_1 : {1} => y = 3); \n"
			+ "foo(x) == def(x); \n"
			+ "PROPERTIES #(x).(x : {2} & foo(x)) \n" + "END";
		compare(expected, module);
	}

	@Test
	public void testRenamingGlobal() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "EXTENDS Naturals \n"
			+ "def(y) == \\A x \\in {1}: y = 3 \n"
			+ "CONSTANTS x\n"
			+ "ASSUME x = 3 /\\  def(x) \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "DEFINITIONS \n"
			+ "def(y) == !(x_1).(x_1 : {1} => y = 3); \n"
			+ "CONSTANTS x\n"
			+ "PROPERTIES x : INTEGER & (x = 3 &  def(x)) \n" + "END";
		compare(expected, module);
	}


	@Test
	public void testRenamingInNext() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "EXTENDS Naturals \n"
			+ "VARIABLES x \n"
			+ "Init == x = 1 \n"
			+ "def(y) == \\A a \\in {1}: y = 3 \n"
			+ "Next == x' = x+1 /\\ \\A a \\in {2}: def(a) \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "DEFINITIONS def(y) == !(a_1).(a_1 : {1} => y = 3); \n"
			+ "VARIABLES x\n"
			+ "INVARIANT x : INTEGER \n"
			+ "INITIALISATION x:(x = 1) \n"
			+ "OPERATIONS Next = SELECT !(a).(a : {2} => def(a)) THEN x := x+1 END \n"
			+ "END";
		compare(expected, module);
	}

	@Test
	public void testUnboundedQuantifierInDefinition() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "EXTENDS Naturals \n"
			+ "P(y) == \\E z : z = y \n"
			+ "ASSUME \\E z \\in {1} : P(z) \n"
			+ "=================================";

		// z must be renamed, because P(z) would be #(z).(z = z)
		final String expected = "MACHINE Testing\n"
			+ "DEFINITIONS P(y) == #(z_1).(z_1 = y) \n"
			+ "PROPERTIES #(z).(z : {1} & P(z)) \n"
			+ "END";
		compare(expected, module);
	}

	@Test
	public void testRenamingInLetDefinition() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "ASSUME LET def(y) == \\A x \\in {1}: y = 3 IN \\E x \\in {3}: def(x) \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "PROPERTIES #(x).(x : {3} & !(x_1).(x_1 : {1} => x = 3)) \n"
			+ "END";
		compare(expected, module);
	}

	@Test
	public void testRenamingWithPassedParameter() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "def(y) == \\A x \\in {1}: y = 3 \n"
			+ "foo(z) == def(z) \n"
			+ "ASSUME \\E x \\in {3}: foo(x) \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "DEFINITIONS def(y) == !(x_1).(x_1 : {1} => y = 3); \n"
			+ "foo(z) == def(z) \n"
			+ "PROPERTIES #(x).(x : {3} & foo(x)) \n"
			+ "END";
		compare(expected, module);
	}

	@Test
	public void testRenamingInOperationWithExistingName() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "EXTENDS Naturals \n"
			+ "VARIABLES x, a_1 \n"
			+ "Init == x = 1 /\\ a_1 = 5 \n"
			+ "Op(a) == x' = a /\\ UNCHANGED a_1 \n"
			+ "Next == \\E a \\in {1,2} : Op(a + a_1) \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "VARIABLES x, a_1 \n"
			+ "INVARIANT x : INTEGER & a_1 : INTEGER \n"
			+ "INITIALISATION x,a_1:(x = 1 & a_1 = 5) \n"
			+ "OPERATIONS \n"
			+ " Op(a) = SELECT #(a_2).(a_2 : {1,2} & a = a_2 + a_1) THEN x := a END \n"
			+ "END";
		compare(expected, module);
	}

	@Test
	public void testRenamingWithExistingName() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "CONSTANTS x_1 \n"
			+ "def(y) == \\A x \\in {1}: y = x_1 \n"
			+ "ASSUME x_1 = 3 /\\ \\E x \\in {3}: def(x) \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "DEFINITIONS def(y) == !(x_2).(x_2 : {1} => y = x_1) \n"
			+ "CONSTANTS x_1 \n"
			+ "PROPERTIES x_1 : INTEGER & (x_1 = 3 & #(x).(x : {3} & def(x))) \n"
			+ "END";
		compare(expected, module);
	}

	@Test
	public void testRenamingOfOperationParameters() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "EXTENDS Naturals \n"
			+ "VARIABLES x \n"
			+ "Init == x = 1 \n"
			+ "Next == LET P(y) == \\E a \\in {5} : x' = 10*y + a IN \\E a \\in {1,2} : P(a) \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "VARIABLES x \n"
			+ "INVARIANT x : INTEGER \n"
			+ "INITIALISATION x : (x = 1) \n"
			+ "OPERATIONS P(a, a_1) = SELECT a : {1,2} & a_1 : {5} THEN x := 10*a + a_1 END \n"
			+ "END";
		compare(expected, module, "INIT Init NEXT Next");
	}
}
