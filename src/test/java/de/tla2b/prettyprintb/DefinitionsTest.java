package de.tla2b.prettyprintb;

import org.junit.Test;

import static de.tla2b.util.TestUtil.compare;

public class DefinitionsTest {

	@Test
	public void testMakePredicate() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "foo == TRUE \n"
			+ "ASSUME foo\n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "DEFINITIONS foo == TRUE;"
			+ "PROPERTIES foo = TRUE\n"
			+ "END";
		compare(expected, module);
	}

	@Test
	public void testPredicate() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "foo == TRUE = TRUE \n"
			+ "ASSUME foo\n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "DEFINITIONS foo == TRUE= TRUE;"
			+ "PROPERTIES foo\n"
			+ "END";
		compare(expected, module);
	}

	@Test
	public void testGoalDefinition() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "EXTENDS Naturals \n"
			+ "VARIABLES x, y \n"
			+ "Init == x = 1 /\\ y = 1 \n"
			+ "GOAL == 1=1 \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "DEFINITIONS GOAL == 1 = 1;"
			+ "VARIABLES x, y\n"
			+ "INVARIANT x : INTEGER & y : INTEGER \n"
			+ "INITIALISATION  x, y:(x = 1 & y = 1) \n"
			+ "END";
		compare(expected, module);
	}

	@Test
	public void testOverriddenConstantWithParameter() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "EXTENDS Naturals \n"
			+ "CONSTANTS F(_) \n"
			+ "MyF(n) == n+1 \n"
			+ "ASSUME F(2) = 3 \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "DEFINITIONS MyF(n) == n+1 \n"
			+ "PROPERTIES MyF(2) = 3 \n"
			+ "END";
		compare(expected, module, "CONSTANTS F <- MyF");
	}

	@Test
	public void testOperationNameWithDots() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "EXTENDS Naturals \n"
			+ "VARIABLES x \n"
			+ "a ... b == x' = a+b \n"
			+ "dotdotdot(a,b) == x' = a*b \n"
			+ "Init == x = 1 \n"
			+ "Next == (x ... 1) \\/ dotdotdot(x,2) \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "VARIABLES x\n"
			+ "INVARIANT x : INTEGER \n"
			+ "INITIALISATION x:(x = 1) \n"
			+ "OPERATIONS \n"
			+ " `dot dot dot`(a,b) = SELECT a = x & b = 1 THEN x := a+b END; \n"
			+ " dotdotdot(a,b) = SELECT a = x & b = 2 THEN x := a*b END \n"
			+ "END";
		compare(expected, module);
	}

	@Test
	public void testOperatorNameWithDots() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "a ... b == a = b \n"
			+ "dotdotdot(a,b) == a /= b \n"
			+ "ASSUME 1 ... 1 /\\ dotdotdot(1,2) \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "DEFINITIONS `dot dot dot`(a,b) == a = b; dotdotdot(a,b) == a /= b \n"
			+ "PROPERTIES `dot dot dot`(1,1) & dotdotdot(1,2) \n"
			+ "END";
		compare(expected, module);
	}

	@Test
	public void testDefinitionWithTypesOfFirstCall() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "Pair(a, b) == <<a, b>> \n"
			+ "ASSUME Pair(1, 2) = <<1, 2>> /\\ Pair(1, TRUE)[1] = 1 \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "DEFINITIONS Pair(a, b) == [a, b] \n"
			+ "PROPERTIES Pair(1, 2) = [1, 2] & prj1(INTEGER, BOOL)((1, TRUE)) = 1 \n"
			+ "END";
		compare(expected, module);
	}

	@Test
	public void testOwnDefinitionOfBuiltInOperator() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "a % b == {a, b} \n"
			+ "Len(s) == s \n"
			+ "ASSUME 1 % 2 = {1, 2} /\\ Len(TRUE) \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "DEFINITIONS `%`(a,b) == {a, b}; Len(s) == s \n"
			+ "PROPERTIES `%`(1,2) = {1, 2} & Len(TRUE) = TRUE \n"
			+ "END";
		compare(expected, module);
	}

	@Test
	public void testOwnDefinitionOfBuiltInOperatorAsAction() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "VARIABLES x \n"
			+ "a % b == x = a /\\ x' = b \n"
			+ "Init == x = 1 \n"
			+ "Next == 1 % 2 \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "VARIABLES x \n"
			+ "INVARIANT x : INTEGER \n"
			+ "INITIALISATION x:(x = 1) \n"
			+ "OPERATIONS `%`(a,b) = SELECT a = 1 & b = 2 & x = a THEN x := b END \n"
			+ "END";
		compare(expected, module);
	}

	@Test
	public void testOwnDefinitionOfBuiltInOperatorInInstance() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "---- MODULE Inner ---- \n"
			+ "CONSTANTS c \n"
			+ "a % b == {a, b} \n"
			+ "P == 1 % c = {1, 2} \n"
			+ "==== \n"
			+ "I == INSTANCE Inner WITH c <- 2 \n"
			+ "ASSUME I!P \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "DEFINITIONS `I!%`(a,b) == {a, b}; `I!P` == `I!%`(1,2) = {1, 2} \n"
			+ "PROPERTIES `I!P` \n"
			+ "END";
		compare(expected, module);
	}

	@Test
	public void testBuiltInOperatorOfNamedInstance() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "N == INSTANCE Naturals \n"
			+ "S == INSTANCE Sequences \n"
			+ "ASSUME N!+(1, 2) \\in N!Nat /\\ N!>(S!Len(<<1>>), 0) \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "PROPERTIES 1 + 2 : NATURAL & size([1]) > 0 \n"
			+ "END";
		compare(expected, module);
	}

	@Test
	public void testOverriddenDefinitionInNestedCallAndLet() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "EXTENDS Naturals \n"
			+ "Foo(a) == a + 1 \n"
			+ "Bar(a) == a + 2 \n"
			+ "ASSUME Foo(Foo(1)) = 5 /\\ (LET y == Foo(1) IN Foo(y)) = 5 \n"
			+ "=================================";
		final String config = "CONSTANTS Foo <- Bar";

		final String expected = "MACHINE Testing\n"
			+ "DEFINITIONS Bar(a) == a + 2; \n"
			+ "PROPERTIES Bar(Bar(1)) = 5 & Bar(Bar(1)) = 5 \n"
			+ "END";
		compare(expected, module, config);
	}

	@Test
	public void testStringInInstance() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "---- MODULE Inner ---- \n"
			+ "CONSTANTS c \n"
			+ "A == \"a\" \n"
			+ "==== \n"
			+ "I == INSTANCE Inner WITH c <- 1 \n"
			+ "ASSUME I!A = \"a\" \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "DEFINITIONS `I!A` == \"a\" \n"
			+ "PROPERTIES `I!A` = \"a\" \n"
			+ "END";
		compare(expected, module);
	}

	@Test
	public void testRecordInInstance() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "---- MODULE Inner ---- \n"
			+ "CONSTANTS c \n"
			+ "A(r) == [r EXCEPT !.foo = \"a\"].foo \n"
			+ "==== \n"
			+ "I == INSTANCE Inner WITH c <- 1 \n"
			+ "ASSUME I!A([foo |-> \"b\"]) = \"a\" \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "DEFINITIONS `I!A`(r) == rec(foo : \"a\")'foo \n"
			+ "PROPERTIES `I!A`(rec(foo : \"b\")) = \"a\" \n"
			+ "END";
		compare(expected, module);
	}
}
