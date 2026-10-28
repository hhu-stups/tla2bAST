package de.tla2b.prettyprintb;

import org.junit.Test;

import static de.tla2b.util.TestUtil.compare;

/**
 * Tests whether definitions are translated as B predicate or expression definitions.
 */
public class PredicateVsExpressionTest {

	@Test
	public void testLetDefinitionAsPredicate() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "P(v) == LET Q == v \\in {1} IN Q \n"
			+ "ASSUME P(1) \n"
			+ "=================================";
		final String expected = "MACHINE Testing\n"
			+ "DEFINITIONS P(v) == v : {1} \n"
			+ "PROPERTIES P(1) \n"
			+ "END";
		compare(expected, module);
	}

	@Test
	public void testLetDefinitionWithParameterAsPredicate() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "EXTENDS Naturals \n"
			+ "P(v) == LET Q(w) == w > 1 IN Q(v) \n"
			+ "ASSUME P(2) /\\ (P(3) = TRUE) \n"
			+ "=================================";
		final String expected = "MACHINE Testing\n"
			+ "DEFINITIONS P(v) == v > 1 \n"
			+ "PROPERTIES P(2) & bool(P(3)) = TRUE \n"
			+ "END";
		compare(expected, module);
	}

	@Test
	public void testNotInAsPredicate() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "P(x) == x \\notin {1} \n"
			+ "ASSUME P(2) \n"
			+ "=================================";
		final String expected = "MACHINE Testing\n"
			+ "DEFINITIONS P(x) == x /: {1} \n"
			+ "PROPERTIES P(2) \n"
			+ "END";
		compare(expected, module);
	}

	@Test
	public void testAssertAsPredicate() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "EXTENDS TLC \n"
			+ "Check(x) == Assert(x = 1, \"fail\") \n"
			+ "ASSUME Check(1) \n"
			+ "=================================";
		final String expected = "MACHINE Testing\n"
			+ "DEFINITIONS ASSERT_TRUE(P, Msg) == btrue; "
			+ "EXTERNAL_PREDICATE_ASSERT_TRUE == BOOL * STRING; "
			+ "Check(x) == ASSERT_TRUE(bool(x = 1), \"fail\") \n"
			+ "PROPERTIES Check(1) \n"
			+ "END";
		compare(expected, module);
	}
}
