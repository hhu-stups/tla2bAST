package de.tla2b.prettyprintb;

import de.tla2bAst.Translator;

import org.junit.Test;

import static de.tla2b.util.TestUtil.compare;
import static de.tla2b.util.TestUtil.getAstStringofBMachineString;
import static de.tla2b.util.TestUtil.getTreeAsString;
import static org.junit.Assert.assertEquals;

public class BBuiltInsTest {

	@Test
	public void testBoolean() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "ASSUME TRUE \\in BOOLEAN\n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "PROPERTIES TRUE : BOOL \n" + "END";
		compare(expected, module);
	}

	// these modules are files, because they extend the module TLA2B
	private static void compareStandardModule(String name, String expected) throws Exception {
		Translator translator = new Translator("src/test/resources/prettyprint/standardModules/" + name + ".tla");
		assertEquals(getAstStringofBMachineString(expected), getTreeAsString(translator.translate()));
	}

	@Test
	public void testSetSummation() throws Exception {
		compareStandardModule("SetSummation", "MACHINE SetSummation\n"
			+ "PROPERTIES SIGMA(t_).(t_ : {1,2,3}|t_) = 6 \n" + "END");
	}

	@Test
	public void testSetProduct() throws Exception {
		compareStandardModule("SetProduct", "MACHINE SetProduct\n"
			+ "PROPERTIES PI(t_).(t_ : {1,2,3}|t_) = 6 \n" + "END");
	}

	@Test
	public void testString() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "ASSUME \"abc\" \\in STRING\n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "PROPERTIES \"abc\" : STRING \n" + "END";
		compare(expected, module);
	}

	@Test
	public void testBoolValue() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "ASSUME TRUE \n" + "=================================";

		final String expected = "MACHINE Testing\n"
			+ "PROPERTIES TRUE = TRUE \n" + "END";
		compare(expected, module);
	}

	@Test
	public void testBoolValue2() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "ASSUME TRUE = FALSE \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "PROPERTIES TRUE = FALSE \n" + "END";
		compare(expected, module);
	}
}
