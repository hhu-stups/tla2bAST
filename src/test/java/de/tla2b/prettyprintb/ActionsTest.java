package de.tla2b.prettyprintb;

import de.tla2b.exceptions.SemanticErrorException;
import org.junit.Ignore;
import org.junit.Test;

import static de.tla2b.util.TestUtil.compare;

public class ActionsTest {

	@Test
	public void testOperation1() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "EXTENDS Naturals \n"
			+ "VARIABLES x, y \n"
			+ "Init == x = 1 /\\ y = 1 \n"
			+ "Next == x' \\in 1..5 /\\ UNCHANGED y \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "VARIABLES x, y\n"
			+ "INVARIANT x : INTEGER & y : INTEGER \n"
			+ "INITIALISATION  x, y:(x = 1 & y = 1) \n"
			+ "OPERATIONS \n"
			+ " Next = ANY x_n WHERE x_n : INTEGER "
			+ " & x_n : 1..5 THEN x := x_n END \n"
			+ "END";
		compare(expected, module);
	}

	@Test
	public void testOperation2() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "EXTENDS Naturals \n"
			+ "VARIABLES x, y \n"
			+ "Init == x = 1 /\\ y = 1 \n"
			+ "Next == x = 2 /\\ x' = 1 /\\ y' = y\n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "VARIABLES x, y\n"
			+ "INVARIANT x : INTEGER & y : INTEGER \n"
			+ "INITIALISATION  x, y:(x = 1 & y = 1) \n"
			+ "OPERATIONS Next = SELECT x = 2 THEN x,y := 1,y END \n"
			+ "END";
		compare(expected, module);
	}

	@Test
	public void testOperation3() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "EXTENDS Naturals \n"
			+ "VARIABLES x, y \n"
			+ "Init == x = 1 /\\ y = 1 \n"
			+ "Next == x < 2 /\\ x' = 1 /\\ y' = y\n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "VARIABLES x, y\n"
			+ "INVARIANT x : INTEGER & y : INTEGER \n"
			+ "INITIALISATION  x, y:(x = 1 & y = 1) \n"
			+ "OPERATIONS Next = SELECT x < 2 THEN x,y := 1,y END \n"
			+ "END";
		compare(expected, module);
	}

	@Test
	public void testOperation4() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
				+ "EXTENDS Naturals \n"
				+ "VARIABLES x, y \n"
				+ "Init == x = 1 /\\ y = 1 \n"
				+ "Next == x < 2 /\\ x' < x /\\ y' > y + x\n"
				+ "=================================";

		final String expected = "MACHINE Testing\n"
				+ "VARIABLES x, y\n"
				+ "INVARIANT x : INTEGER & y : INTEGER \n"
				+ "INITIALISATION  x, y:(x = 1 & y = 1) \n"
				+ "OPERATIONS Next = ANY x_n, y_n WHERE x < 2 & x_n : INTEGER & y_n : INTEGER & x_n < x & y_n > y + x THEN x,y := x_n,y_n END \n"
				+ "END";
		compare(expected, module);
	}

	@Test
	public void testUnchangedOnTopLevel() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
				+ "EXTENDS Naturals \n"
				+ "VARIABLES x, y \n"
				+ "Init == x = 1 /\\ y = 1 \n"
				+ "Next == x < 2 /\\ x' = 1 /\\ UNCHANGED y\n"
				+ "=================================";

		final String expected = "MACHINE Testing\n"
				+ "VARIABLES x, y\n"
				+ "INVARIANT x : INTEGER & y : INTEGER \n"
				+ "INITIALISATION  x, y:(x = 1 & y = 1) \n"
				+ "OPERATIONS Next = SELECT x < 2 THEN x:= 1 END \n"
				+ "END";
		compare(expected, module);
	}

	@Test
	public void testUnchangedOnly() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
				+ "EXTENDS Naturals \n"
				+ "VARIABLES x, y \n"
				+ "Init == x = 1 /\\ y = 1 \n"
				+ "Next == UNCHANGED <<x,y>>\n"
				+ "=================================";

		final String expected = "MACHINE Testing\n"
				+ "VARIABLES x, y\n"
				+ "INVARIANT x : INTEGER & y : INTEGER \n"
				+ "INITIALISATION  x, y:(x = 1 & y = 1) \n"
				+ "OPERATIONS Next = BEGIN skip END \n"
				+ "END";
		compare(expected, module);
	}

	@Test
	public void testSpecification() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
				+ "EXTENDS Naturals \n"
				+ "VARIABLES x \n"
				+ "Init == x = 1 \n"
				+ "Next == x' \\in 1..5 \n"
				+ "Spec == Init /\\ [][Next]_x \n"
				+ "=================================";

		final String expected = "MACHINE Testing\n"
				+ "DEFINITIONS Init == x=1 \n"
				+ "VARIABLES x \n"
				+ "INVARIANT x : INTEGER \n"
				+ "INITIALISATION  x:(Init) \n"
				+ "OPERATIONS \n"
				+ " Next = ANY x_n WHERE x_n : INTEGER "
				+ " & x_n : 1..5 THEN x := x_n END \n"
				+ "END";
		compare(expected, module);
	}

	@Ignore
	@Test
	public void testPrimedTuple() throws Exception {
		// TODO: implement
		final String module = "-------------- MODULE Testing ----------------\n"
				+ "EXTENDS Naturals \n"
				+ "VARIABLES x, y, b \n"
				+ "Init == <<x,y,b>> = <<1,1,FALSE>> \n"
				+ "Next == <<x,y,b>>' = <<x+1,y-1,~b>>\n"
				+ "=================================";

		final String expected = "MACHINE Testing\n"
				+ "VARIABLES x, y, b\n"
				+ "INVARIANT x : INTEGER & y : INTEGER & b : BOOL \n"
				+ "INITIALISATION  x, y, b:(x = 1 & y = 1 & b = FALSE) \n"
				+ "OPERATIONS Next = BEGIN x,y,b := x+1,y-1,bool(b = FALSE) END \n"
				+ "END";
		compare(expected, module);
	}

	@Ignore
	@Test
	public void testPrimedDefinition() throws Exception {
		// TODO: implement
		final String module = "-------------- MODULE Testing ----------------\n"
				+ "EXTENDS Naturals \n"
				+ "VARIABLES x, y, b \n"
				+ "Init == <<x,y,b>> = <<1,1,FALSE>> \n"
				+ "NextDef(s,t,u) == s=t+2 /\\ u=TRUE \n"
				+ "Next == NextDef(x,y,b)' /\\ y'=y-1 \n"
				+ "=================================";

		final String expected = "MACHINE Testing\n"
				+ "VARIABLES x, y, b\n"
				+ "INVARIANT x : INTEGER & y : INTEGER & b : BOOL \n"
				+ "INITIALISATION  x, y, b:(x = 1 & y = 1 & b = FALSE) \n"
				+ "OPERATIONS Next = ANY x_n, y_n WHERE x_n : INTEGER & y_n : INTEGER & x_n = y_n+2 & y_n = y-1 THEN x,y,b := x_n,y_n,TRUE END \n"
				+ "END";
		compare(expected, module);
	}

	@Test
	public void testAlwaysDisabled() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
				+ "Init == TRUE \n"
				+ "Next == FALSE\n"
				+ "=================================";

		final String expected = "MACHINE Testing\n"
				+ "OPERATIONS Next = SELECT FALSE = TRUE THEN skip END \n"
				+ "END";
		compare(expected, module);
	}

	@Test
	public void testAlwaysEnabled() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
				+ "Init == TRUE \n"
				+ "Next == TRUE\n"
				+ "=================================";

		final String expected = "MACHINE Testing\n"
				+ "OPERATIONS Next = SELECT TRUE = TRUE THEN skip END \n"
				+ "END";
		compare(expected, module);
	}

	@Test
	public void testAngleAct() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
				+ "EXTENDS Naturals \n"
				+ "VARIABLES x \n"
				+ "AngleActDef == x' \\in 1..3 \n"
				+ "Init == x = 1 \n"
				+ "Next == <<AngleActDef>>_x \n"
				+ "=================================";

		// <<AngleAct>>_x means: AngleAct AND x'/=x
		final String expected = "MACHINE Testing\n"
				+ "DEFINITIONS AngleActDef == x_n : 1..3"
				+ "VARIABLES x\n"
				+ "INVARIANT x : INTEGER \n"
				+ "INITIALISATION  x:(x = 1) \n"
				+ "OPERATIONS Next = ANY x_n WHERE x_n : INTEGER & (AngleActDef & not(x_n = x)) THEN x := x_n END \n"
				+ "END";
		compare(expected, module);
	}

	@Test
	public void testSquaredAct() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
				+ "EXTENDS Naturals \n"
				+ "VARIABLES x \n"
				+ "SquaredActDef == x' \\in 1..3 \n"
				+ "Init == x = 1 \n"
				+ "Next == [SquaredActDef]_x \n"
				+ "=================================";

		// [SquaredAct]_x means: SquaredAct OR x'=x
		final String expected = "MACHINE Testing\n"
				+ "VARIABLES x\n"
				+ "INVARIANT x : INTEGER \n"
				+ "INITIALISATION  x:(x = 1) \n"
				+ "OPERATIONS \n"
				+ " SquaredActDef = ANY x_n WHERE x_n : INTEGER & x_n : 1..3 THEN x := x_n END; \n"
				+ " Next1 = BEGIN skip END \n"
				+ "END";
		compare(expected, module);
	}

	@Test(expected = SemanticErrorException.class)
	public void testMissingInit() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
				+ "EXTENDS Naturals \n"
				+ "VARIABLES x \n"
				+ "Next == x'=x+1 \n"
				+ "=================================";

		compare("MACHINE Testing END", module);
	}

	@Test
	public void testActionArgument() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
				+ "EXTENDS Naturals \n"
				+ "VARIABLES x \n"
				+ "Init == x = 1 \n"
				+ "Op(y) == x' = y \n"
				+ "Next == Op(2) \n"
				+ "=================================";

		final String expected = "MACHINE Testing\n"
				+ "VARIABLES x\n"
				+ "INVARIANT x : INTEGER \n"
				+ "INITIALISATION x:(x = 1) \n"
				+ "OPERATIONS Op(y) = SELECT y = 2 THEN x := y END \n"
				+ "END";
		compare(expected, module);
	}

	@Test
	public void testActionArgumentsSwapped() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
				+ "EXTENDS Naturals \n"
				+ "VARIABLES x \n"
				+ "Init == x = 1 \n"
				+ "Op(a,b) == x' = 10*a + b \n"
				+ "Next == \\E a \\in {1}, b \\in {2} : Op(b,a) \n"
				+ "=================================";

		final String expected = "MACHINE Testing\n"
				+ "VARIABLES x\n"
				+ "INVARIANT x : INTEGER \n"
				+ "INITIALISATION x:(x = 1) \n"
				+ "OPERATIONS Op(a,b) = SELECT b : {1} & a : {2} THEN x := 10*a + b END \n"
				+ "END";
		compare(expected, module);
	}

	@Test
	public void testActionArgumentOfNestedCall() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
				+ "EXTENDS Naturals \n"
				+ "VARIABLES x \n"
				+ "Init == x = 1 \n"
				+ "Inner(z) == x' = z \n"
				+ "Outer(y) == Inner(y+1) \n"
				+ "Next == Outer(2) \n"
				+ "=================================";

		final String expected = "MACHINE Testing\n"
				+ "VARIABLES x\n"
				+ "INVARIANT x : INTEGER \n"
				+ "INITIALISATION x:(x = 1) \n"
				+ "OPERATIONS Inner(z) = SELECT z = 2+1 THEN x := z END \n"
				+ "END";
		compare(expected, module);
	}

	@Test
	public void testActionArgumentPassedThroughDefinitions() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
				+ "EXTENDS Naturals \n"
				+ "VARIABLES x \n"
				+ "Init == x = 1 \n"
				+ "a0(self) == x' = self \n"
				+ "proc(self) == a0(self) \n"
				+ "Next == \\E self \\in {0,1} : proc(self) \n"
				+ "=================================";

		final String expected = "MACHINE Testing\n"
				+ "VARIABLES x\n"
				+ "INVARIANT x : INTEGER \n"
				+ "INITIALISATION x:(x = 1) \n"
				+ "OPERATIONS a0(self) = SELECT self : {0,1} THEN x := self END \n"
				+ "END";
		compare(expected, module);
	}

	@Test
	public void testActionArgumentUsesDefinition() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
				+ "EXTENDS Naturals \n"
				+ "VARIABLES x \n"
				+ "Init == x = 1 \n"
				+ "Two == 2 \n"
				+ "Op(y) == x' = y \n"
				+ "Next == Op(Two) \n"
				+ "=================================";

		final String expected = "MACHINE Testing\n"
				+ "DEFINITIONS Two == 2 \n"
				+ "VARIABLES x\n"
				+ "INVARIANT x : INTEGER \n"
				+ "INITIALISATION x:(x = 1) \n"
				+ "OPERATIONS Op(y) = SELECT y = Two THEN x := y END \n"
				+ "END";
		compare(expected, module);
	}

	@Test
	public void testOperationsWithSameName() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
				+ "EXTENDS Naturals \n"
				+ "VARIABLES x \n"
				+ "Init == x = 1 \n"
				+ "Op(y) == x' = y \n"
				+ "Next == \\/ Op(2) \n"
				+ "        \\/ Op(3) \n"
				+ "=================================";

		final String expected = "MACHINE Testing\n"
				+ "VARIABLES x\n"
				+ "INVARIANT x : INTEGER \n"
				+ "INITIALISATION x:(x = 1) \n"
				+ "OPERATIONS \n"
				+ " Op(y) = CHOICE SELECT y = 2 THEN x := y END OR SELECT y = 3 THEN x := y END END \n"
				+ "END";
		compare(expected, module);
	}

	@Test
	public void testActionParametersUseNamesOfDefinition() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
				+ "EXTENDS Naturals \n"
				+ "VARIABLES x \n"
				+ "Init == x = 1 \n"
				+ "Op(y) == \\E a \\in {5} : x' = 10*y + a \n"
				+ "Next == \\E a \\in {1,2} : Op(a) \n"
				+ "=================================";

		final String expected = "MACHINE Testing\n"
				+ "VARIABLES x\n"
				+ "INVARIANT x : INTEGER \n"
				+ "INITIALISATION x:(x = 1) \n"
				+ "OPERATIONS \n"
				+ " Op(y,a) = SELECT y : {1,2} & a : {5} THEN x := 10*y + a END \n"
				+ "END";
		compare(expected, module);
	}

	@Test
	public void testActionArgumentUsesVariableOfCaller() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
				+ "EXTENDS Naturals \n"
				+ "VARIABLES x \n"
				+ "Init == x = 1 \n"
				+ "Op(a) == x' = a \n"
				+ "Next == \\E a, b \\in {1,2} : Op(a+1) \n"
				+ "=================================";

		final String expected = "MACHINE Testing\n"
				+ "VARIABLES x\n"
				+ "INVARIANT x : INTEGER \n"
				+ "INITIALISATION x:(x = 1) \n"
				+ "OPERATIONS \n"
				+ " Op(a) = SELECT #(a_1,b).(a_1 : {1,2} & b : {1,2} & a = a_1+1) THEN x := a END \n"
				+ "END";
		compare(expected, module);
	}

	@Test
	public void testPrimedActionArgumentInInstance() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
				+ "EXTENDS Naturals \n"
				+ "VARIABLES x \n"
				+ "---- MODULE Inner ---- \n"
				+ "EXTENDS Naturals \n"
				+ "VARIABLES z \n"
				+ "Op(y) == y = z+1 \n"
				+ "Step == Op(z') \n"
				+ "==== \n"
				+ "I == INSTANCE Inner WITH z <- x \n"
				+ "Init == x = 1 \n"
				+ "Next == I!Step \n"
				+ "=================================";

		final String expected = "MACHINE Testing\n"
				+ "VARIABLES x\n"
				+ "INVARIANT x : INTEGER \n"
				+ "INITIALISATION x:(x = 1) \n"
				+ "OPERATIONS \n"
				+ " `I!Op` = ANY x_n WHERE x_n = x+1 & x_n : INTEGER THEN x := x_n END \n"
				+ "END";
		compare(expected, module);
	}

	@Test
	public void testLocalActionUsesVariableOfCaller() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
				+ "EXTENDS Naturals \n"
				+ "VARIABLES x \n"
				+ "Init == x = 1 \n"
				+ "Next == \\E a \\in {1,2} : LET Op(y) == x' = a + y IN Op(3) \n"
				+ "=================================";

		final String expected = "MACHINE Testing\n"
				+ "VARIABLES x\n"
				+ "INVARIANT x : INTEGER \n"
				+ "INITIALISATION x:(x = 1) \n"
				+ "OPERATIONS \n"
				+ " Op(a) = SELECT a : {1,2} THEN x := a + 3 END \n"
				+ "END";
		compare(expected, module);
	}

	@Test
	public void testPrimedActionArgument() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
				+ "EXTENDS Naturals \n"
				+ "VARIABLES x \n"
				+ "Init == x = 1 \n"
				+ "Inner(v,w) == w = v+1 \n"
				+ "Outer(v,w) == Inner(v,w) \n"
				+ "Next == Outer(x,x') \n"
				+ "=================================";

		final String expected = "MACHINE Testing\n"
				+ "VARIABLES x\n"
				+ "INVARIANT x : INTEGER \n"
				+ "INITIALISATION x:(x = 1) \n"
				+ "OPERATIONS \n"
				+ " Inner = ANY x_n WHERE x_n = x+1 & x_n : INTEGER THEN x := x_n END \n"
				+ "END";
		compare(expected, module);
	}

	@Test
	public void testDifferentActionsWithSameName() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
				+ "EXTENDS Naturals \n"
				+ "VARIABLES x \n"
				+ "Init == x = 1 \n"
				+ "Next == (LET Op == x' = 2 IN Op) \\/ (LET Op == x' = 3 IN Op) \n"
				+ "=================================";

		final String expected = "MACHINE Testing\n"
				+ "VARIABLES x\n"
				+ "INVARIANT x : INTEGER \n"
				+ "INITIALISATION x:(x = 1) \n"
				+ "OPERATIONS \n"
				+ " Op = BEGIN x := 2 END; \n"
				+ " Op_2 = BEGIN x := 3 END \n"
				+ "END";
		compare(expected, module);
	}

	@Test
	public void testActionUsedAsOperationAndInExpression() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
				+ "EXTENDS Naturals \n"
				+ "VARIABLES x \n"
				+ "Init == x = 1 \n"
				+ "Inc == x' = x+1 \n"
				+ "Next == (x < 3 /\\ Inc) \\/ Inc \n"
				+ "=================================";

		final String expected = "MACHINE Testing\n"
				+ "VARIABLES x\n"
				+ "INVARIANT x : INTEGER \n"
				+ "INITIALISATION x:(x = 1) \n"
				+ "OPERATIONS \n"
				+ " Next0 = ANY x_n WHERE x < 3 & x_n : INTEGER & x_n = x+1 THEN x := x_n END; \n"
				+ " Inc = BEGIN x := x+1 END \n"
				+ "END";
		compare(expected, module);
	}

	@Test
	public void testPrimedVariableInCalledDefinition() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
				+ "EXTENDS Naturals \n"
				+ "VARIABLES x \n"
				+ "Init == x = 1 \n"
				+ "P == x' < 4 \n"
				+ "Next == x' = x+1 /\\ P \n"
				+ "=================================";

		final String expected = "MACHINE Testing\n"
				+ "DEFINITIONS P == x_n < 4 \n"
				+ "VARIABLES x\n"
				+ "INVARIANT x : INTEGER \n"
				+ "INITIALISATION x:(x = 1) \n"
				+ "OPERATIONS \n"
				+ " Next = ANY x_n WHERE x_n : INTEGER & x_n = x+1 & x_n < 4 THEN x := x_n END \n"
				+ "END";
		compare(expected, module);
	}

	@Test
	public void testNestedTuplesInUnchangedOfDisjunction() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
				+ "EXTENDS Naturals \n"
				+ "VARIABLES x, y, z \n"
				+ "Init == x = 1 /\\ y = 1 /\\ z = 1 \n"
				+ "Next == x' = 2 /\\ (UNCHANGED <<y, <<z>>>> \\/ (y' = 1 /\\ z' = 1)) \n"
				+ "=================================";

		final String expected = "MACHINE Testing\n"
				+ "VARIABLES x, y, z \n"
				+ "INVARIANT x : INTEGER & y : INTEGER & z : INTEGER \n"
				+ "INITIALISATION x,y,z:(x = 1 & y = 1 & z = 1) \n"
				+ "OPERATIONS \n"
				+ " Next = ANY y_n, z_n WHERE y_n : INTEGER & z_n : INTEGER & ((y_n = y & z_n = z) or (y_n = 1 & z_n = 1)) THEN x,y,z := 2,y_n,z_n END \n"
				+ "END";
		compare(expected, module);
	}

	@Test
	public void testSquaredActWithParameters() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
				+ "EXTENDS Naturals \n"
				+ "VARIABLES x, y \n"
				+ "vars == <<x, y>> \n"
				+ "Init == x = 1 /\\ y = 1 \n"
				+ "Set(v) == x' = v /\\ y' = v \n"
				+ "Next == [\\E a \\in {1,2} : Set(a)]_vars \n"
				+ "=================================";

		final String expected = "MACHINE Testing\n"
				+ "DEFINITIONS vars == [x, y] \n"
				+ "VARIABLES x, y \n"
				+ "INVARIANT x : INTEGER & y : INTEGER \n"
				+ "INITIALISATION x,y:(x = 1 & y = 1) \n"
				+ "OPERATIONS \n"
				+ " Set(v) = SELECT v : {1,2} THEN x,y := v,v END; \n"
				+ " Next1 = BEGIN skip END \n"
				+ "END";
		compare(expected, module);
	}

	@Test
	public void testSquaredActInCalledDefinition() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
				+ "EXTENDS Naturals \n"
				+ "VARIABLES x \n"
				+ "Init == x = 1 \n"
				+ "Set(v) == [x' = v]_x \n"
				+ "Next == Set(2) \\/ Set(3) \n"
				+ "=================================";

		final String expected = "MACHINE Testing\n"
				+ "VARIABLES x \n"
				+ "INVARIANT x : INTEGER \n"
				+ "INITIALISATION x:(x = 1) \n"
				+ "OPERATIONS \n"
				+ " Set0(v) = CHOICE SELECT v = 2 THEN x := v END OR SELECT v = 3 THEN x := v END END; \n"
				+ " Set1(v) = CHOICE SELECT v = 2 THEN skip END OR SELECT v = 3 THEN skip END END \n"
				+ "END";
		compare(expected, module);
	}

	@Test
	public void testSquaredAndAngleActInConjunction() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
				+ "EXTENDS Naturals \n"
				+ "VARIABLES x, y \n"
				+ "Init == x = 1 /\\ y = 1 \n"
				+ "Next == [x' = x+1]_x /\\ <<y' = 2>>_y /\\ x' = y \n"
				+ "=================================";

		final String expected = "MACHINE Testing\n"
				+ "VARIABLES x, y \n"
				+ "INVARIANT x : INTEGER & y : INTEGER \n"
				+ "INITIALISATION x,y:(x = 1 & y = 1) \n"
				+ "OPERATIONS \n"
				+ " Next = ANY x_n, y_n WHERE x_n : INTEGER & y_n : INTEGER & (x_n = x+1 or x_n = x) & (y_n = 2 & not(y_n = y)) & x_n = y THEN x,y := x_n,y_n END \n"
				+ "END";
		compare(expected, module);
	}

	@Test
	public void testAssignmentsInInstance() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
				+ "EXTENDS Naturals \n"
				+ "VARIABLES x, y \n"
				+ "---- MODULE Inner ---- \n"
				+ "EXTENDS Naturals \n"
				+ "VARIABLES z, w \n"
				+ "Inc(k) == z < 5 /\\ z' = z+k /\\ UNCHANGED w \n"
				+ "==== \n"
				+ "I == INSTANCE Inner WITH z <- x, w <- y \n"
				+ "Init == x = 1 /\\ y = 1 \n"
				+ "Next == \\E a \\in {1,2} : I!Inc(a) \n"
				+ "=================================";

		final String expected = "MACHINE Testing\n"
				+ "VARIABLES x, y\n"
				+ "INVARIANT x : INTEGER & y : INTEGER \n"
				+ "INITIALISATION x,y:(x = 1 & y = 1) \n"
				+ "OPERATIONS \n"
				+ " `I!Inc`(k) = SELECT k : {1,2} & x < 5 THEN x := x+k END \n"
				+ "END";
		compare(expected, module);
	}
}
