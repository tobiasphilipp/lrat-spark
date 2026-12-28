# lrat-spark

This tool is a checker for LRAT unsatisfiability proofs, implemented and formally verified using SPARK.

Given a formula in DIMACS CNF format and an LRAT proof, the checker outputs `s VERIFIED UNSAT` and exits with code 0 if
the proof is correct. Otherwise it prints `s UNKNOWN` and exits with code 10.

## What is proved

GNATprove verifies the absence of run-time errors throughout the checker and confirms the functional contract of the
checking procedure:

```ada
procedure Check
  (Formula_Filename : in     String;
   Proof_Filename   : in     String;
   Result           :    out Operation_Result_Type)
  with Post => (if Result = Successful then not Satisfiable (Input_Formula));
```

Therefore, if a proof is accepted, the input formula as read is unsatisfiable. The converse is not established; a
correct proof may still be rejected, for example, if it exceeds the specified limits.

The following components are considered trusted:

- GNATprove, its translation to Why3, and the SMT solvers,
- the compiler, the run-time library, and the functional containers of the SPARK library,
- a small module that reads blocks of bytes from a file (`src/common/block_input.adb`), the only part outside SPARK,
- a ghost function that returns a model of a satisfiable formula and has no implementation,
- the formula parser, in the sense that its absence of run-time errors is proved, but no specification relates the
  characters of the file to `Input_Formula`,
- the main program `src/checker.adb`, which prints the verdict and has no contract about it.

## Input formats

**Formula:** The input must be in DIMACS CNF format, with one clause per line. Lines beginning with the character `c`
are treated as comments and are skipped, both before the header and between clauses. An empty line is permitted only at
the end of the file.

**Proof:** The LRAT proof may be provided in either text or binary form. A proof is considered binary if and only if its
first byte is `a` or `d`. There are no restrictions on line length or the number of hints. The entire file is checked,
including content after the empty clause.

For RAT steps, the pivot literal must be the first literal in the clause. If the proof lists resolution candidates in ID
order, an efficient RAT check is performed.

**Limits.**

- Each clause may contain up to 65,536 literals,
- Variables must be less than 2^31 - 1,
- A line in the formula file may contain up to 65,535 characters.

## Build

Building requires GNAT and the SPARK library. SPARK Pro 27.0 is used. The `sparklib.gpr` project file extends
`sparklib_internal`.

```sh
gprbuild -Pchecker -Xver=release            # bin/release/checker
gprbuild -Pchecker -Xver=release -Xlto=yes  # with link-time optimization
make proof                                  # run GNATprove
```

## Usage

```sh
bin/release/checker formula.cnf proof.lrat
```

## References

- Johannes K. Fichte and Tobias Philipp. Verified SAT Redundancy Checking in SPARK. ACM SIGAda Ada Letters 45(1),
  94–101, 2025. https://doi.org/10.1145/3784987.3784998

## License

MIT, see [LICENSE](LICENSE).
