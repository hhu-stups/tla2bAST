package de.tla2b.examples;

import de.tla2bAst.Translator;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;

import static org.junit.Assert.assertTrue;

/**
 * Positions in the .prob file: p3(line,startColumn,endColumn) for the main file, p4(file,line,startColumn,endColumn) for others
 */
public class PositionTest {

	private static final String MAIN = "---- MODULE Main ----\n"
		+ "VARIABLE x\n"
		+ "Seven == 7\n"
		+ "INSTANCE Sub WITH v <- x, K <- Seven\n"
		+ "Init == SInit\n"
		+ "Next == SNext\n"
		+ "====";

	private static final String SUB = "---- MODULE Sub ----\n"
		+ "EXTENDS Naturals\n"
		+ "CONSTANT K\n"
		+ "VARIABLE v\n"
		+ "Small(n) == n < 5\n"
		+ "SInit == v = 1\n"
		+ "SNext == /\\ Small(v)\n"
		+ "         /\\ v < K\n"
		+ "         /\\ v' = v + 1\n"
		+ "====";

	@Rule
	public final TemporaryFolder folder = new TemporaryFolder();

	private void assertProbFileContains(String expected) throws Exception {
		Path main = folder.getRoot().toPath().resolve("Main.tla");
		Files.write(main, MAIN.getBytes(StandardCharsets.UTF_8));
		Files.write(main.resolveSibling("Sub.tla"), SUB.getBytes(StandardCharsets.UTF_8));
		Translator translator = new Translator(main.toString());
		translator.translate();
		translator.createProbFile();
		String prob = new String(Files.readAllBytes(main.resolveSibling("Main.prob")), StandardCharsets.UTF_8);
		assertTrue(prob, prob.contains(expected));
	}

	@Test
	public void testDefinitionCall() throws Exception {
		assertProbFileContains("definition(p4(2,7,13,20),'Small'");
	}

	@Test
	public void testUseOfIdentifier() throws Exception {
		assertProbFileContains("less(p4(2,5,13,17),identifier(p4(2,5,13,13),n)");
	}

	@Test
	public void testDefinitionOfInstance() throws Exception {
		assertProbFileContains("predicate_definition(p4(2,5,1,17),'Small'");
	}

	@Test
	public void testDifferentFilesInConjunction() throws Exception {
		assertProbFileContains("less(p4(2,8,13,17),identifier(p3(4,24,24),x)");
	}
}
