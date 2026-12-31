package de.tla2b.prettyprintb.standardmodules;

import de.tla2bAst.Translator;

import org.junit.Test;

import static de.tla2b.util.TestUtil.compare;
import static org.junit.Assert.assertEquals;


public class ModuleNaturalsTest {

	/*
	 *  >, <, <=, >=
	 */

	@Test
	public void testCompareOperators() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "EXTENDS Naturals \n"
			+ "ASSUME 1 < 2 /\\ 2 > 1 /\\ 1 <= 1 /\\ 1 >= 1 \n"
			+ "=================================";
		final String expected = "MACHINE Testing\n"
			+ "PROPERTIES 1 < 2 & 2 > 1 & 1 <= 1 & 1 >= 1 \n" + "END";
		compare(expected, module);
	}

	@Test
	public void testCompareOperators2() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "EXTENDS Naturals \n"
			+ "ASSUME (1 < 2) = (2 > 1) /\\ (1 <= 1) = (1 >= 1) \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "PROPERTIES bool(1 < 2) = bool(2 > 1) & bool(1 <= 1) = bool(1 >= 1) \n"
			+ "END";
		compare(expected, module);
	}

	/*
	 * Arithmetic operator: +, -, *, %, ^ (\div operator is not tested)
	 */
	@Test
	public void testArithmeticOperators() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "EXTENDS Naturals \n"
			+ "ASSUME 1 + 2 = 4-1 /\\ 1 * 2 = 2 /\\  1 ^ 1 = 1 \n"
			+ "=================================";
		final String expected = "MACHINE Testing\n"
			+ "PROPERTIES 1 + 2 = 4 - 1 & 1 * 2 = 2 & 1 ** 1 = 1 \n"
			+ "END";
		compare(expected, module);
	}

	/*
	 * Interval operator: x .. y
	 */
	@Test
	public void testDotDot() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "EXTENDS Naturals \n"
			+ "ASSUME 1 \\in 1 .. 2 \n"
			+ "=================================";
		final String expected = "MACHINE Testing\n"
			+ "PROPERTIES 1 : 1..2 \n"
			+ "END";
		compare(expected, module);
	}

	@Test
	public void testNat() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "EXTENDS Naturals \n"
			+ "ASSUME 1 \\in Nat \n"
			+ "=================================";
		final String expected = "MACHINE Testing\n"
			+ "PROPERTIES 1 : NATURAL \n"
			+ "END";
		compare(expected, module);
	}

	@Test
	public void testMod() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "EXTENDS Naturals, Integers \n"
			+ "ASSUME (-3) % 2 = 1 \n"
			+ "=================================";
		final String expected = "MACHINE Testing\n"
			+ "DEFINITIONS EXTERNAL_FUNCTION_FDIV == INTEGER*INTEGER --> INTEGER; FDIV(x, y) == x/y \n"
			+ "PROPERTIES -3 - 2 * FDIV(-3, 2) = 1 \n"
			+ "END";
		String translation = Translator.translateModuleString("Testing", module, null);
		assertEquals(expected.replaceAll("\\s", ""), translation.replaceAll("\\s", ""));
	}

	@Test
	public void testFlooredDivIsDeclared() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "EXTENDS Naturals \n"
			+ "ASSUME 7 \\div 2 = 3 \n"
			+ "=================================";
		final String expected = "MACHINE Testing\n"
			+ "DEFINITIONS EXTERNAL_FUNCTION_FDIV == INTEGER*INTEGER --> INTEGER; FDIV(x, y) == x/y \n"
			+ "PROPERTIES FDIV(7, 2) = 3 \n"
			+ "END";
		String translation = Translator.translateModuleString("Testing", module, null);
		assertEquals(expected.replaceAll("\\s", ""), translation.replaceAll("\\s", ""));
	}

}
