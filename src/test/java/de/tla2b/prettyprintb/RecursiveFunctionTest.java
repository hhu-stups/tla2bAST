package de.tla2b.prettyprintb;

import org.junit.Ignore;
import org.junit.Test;

import static de.tla2b.util.TestUtil.compare;

public class RecursiveFunctionTest {

	@Ignore
	@Test
	public void testRecursiveDefinition() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "EXTENDS Naturals \n"
			+ "sum[S \\in SUBSET(Nat)] == IF S = {} THEN 0 ELSE LET x == CHOOSE a \\in S : TRUE IN x + sum[S \\ {x}] \n"
			+ "ASSUME sum[{1,2,3}] = 6 \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n" + "ABSTRACT_CONSTANTS k\n"
			+ "PROPERTIES " + " k : BOOL +-> INTEGER "
			+ "& k = k <+ {TRUE |-> 0, FALSE |-> 0}" + "END";
		compare(expected, module);

	}

	@Ignore
	@Test
	public void testFactorial() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "EXTENDS Naturals \n"
			+ "fac[x \\in Nat] == IF x = 1 THEN 1 ELSE x * fac[x-1]\n"
			+ "ASSUME fac[3] = 6 \n" + "=================================";

		final String expected = "MACHINE Testing\n"
			+ "ABSTRACT_CONSTANTS fac\n"
			+ "PROPERTIES "
			+ "fac = %(x).(x : NATURAL | (%(t_).(t_ = 0 & x = 1 | 1) \\/ %(t_).(t_ = 0 & not(x = 1) | x * fac((x - 1))))(0)) & fac(3) = 6 \n"
			+ "END";
		compare(expected, module);

	}

	@Ignore
	@Test
	public void testFactorial2() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "EXTENDS Naturals \n"
			+ "fac[x \\in Nat] == 5 + IF x = 1 THEN 1 ELSE x * fac[x-1]\n"
			+ "ASSUME fac[3] = 56 \n" + "=================================";

		final String expected = "MACHINE Testing\n"
			+ "ABSTRACT_CONSTANTS fac\n"
			+ "PROPERTIES "
			+ "fac = %(x).(x : NATURAL | 5 + (%(t_).(t_ = 0 & x = 1 | 1) \\/ %(t_).(t_ = 0 & not(x = 1) | x * fac((x - 1))))(0)) & fac(3) = 56 \n"
			+ "END";
		compare(expected, module);
	}

	@Ignore
	@Test
	public void testSum() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "EXTENDS Integers, FiniteSets \n"
			+ "	Sum[x \\in Nat] == IF x = 0 THEN 0 ELSE x + Sum[x-1] \n"
			+ "ASSUME 6 = Sum[3] \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "ABSTRACT_CONSTANTS Sum\n"
			+ "PROPERTIES "
			+ "Sum = %(x).(x : NATURAL | (%(t_).(t_ = 0 & x = 0 | 0) \\/ %(t_).(t_ = 0 & not(x = 0) | x + Sum((x - 1))))(0)) & 6 = Sum(3) \n"
			+ "END";
		compare(expected, module);
	}



	@Test
	public void testRecursiveFunctionsWithSameName() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "EXTENDS Naturals \n"
			+ "A(k) == LET f[n \\in 0..5] == IF n = 0 THEN k + k ELSE f[n-1] IN f[3] \n"
			+ "B == LET f[n \\in 0..5] == IF n = 0 THEN 1 ELSE 2 + f[n-1] IN f[3] \n"
			+ "ASSUME A(1) = 2 /\\ B = 7 \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "DEFINITIONS A(k) == f(k)(3); B == f_1(3) \n"
			+ "ABSTRACT_CONSTANTS f, f_1 \n"
			+ "PROPERTIES f = %(k).(k : INTEGER | %(n).(n : 0..5 | IF n = 0 THEN k + k ELSE f(k)(n-1) END)) \n"
			+ "& f_1 = %(n).(n : 0..5 | IF n = 0 THEN 1 ELSE 2 + f_1(n-1) END) \n"
			+ "& (A(1) = 2 & B = 7) \n"
			+ "END";
		compare(expected, module);
	}

	@Test
	public void testRecursiveFunctionInInstance() throws Exception {
		final String module = "-------------- MODULE Testing ----------------\n"
			+ "---- MODULE Inner ---- \n"
			+ "CONSTANT c \n"
			+ "f[s \\in SUBSET {1, 2}] == IF s = {} THEN c ELSE f[s \\ {CHOOSE x \\in s : TRUE}] \n"
			+ "==== \n"
			+ "I == INSTANCE Inner WITH c <- 3 \n"
			+ "ASSUME I!f[{1}] = 3 \n"
			+ "=================================";

		final String expected = "MACHINE Testing\n"
			+ "DEFINITIONS CHOOSE(X) == \"a member of X\"; EXTERNAL_FUNCTION_CHOOSE(T) == POW(T) --> T; \n"
			+ "ABSTRACT_CONSTANTS `I!f` \n"
			+ "PROPERTIES `I!f` = %(s).(s : POW({1, 2}) | IF s = {} THEN 3 ELSE `I!f`(s - {CHOOSE({x | x : s & TRUE = TRUE})}) END) \n"
			+ "& `I!f`({1}) = 3 \n"
			+ "END";
		compare(expected, module);
	}
}
