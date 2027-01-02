module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `Tong2010/`
-- (`Basic/`, `External/` and the paper's library), the paper's Solution in `palomar/`, but not the
-- Challenge, which holds a copy of the paper's definitions under the library's names, and every
-- module of the libraries that this repository requires. Generate the lines with
--   { find Tong2010 -name '*.lean'; (cd palomar && find . -name Solution.lean)
--     for p in MarkovChains NetworkScience NetSciConnectivity; do
--       (cd .lake/packages/$p && find $p -name '*.lean' && ls $p.lean); done; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort -u
import all MarkovChains
import all MarkovChains.Basic
import all MarkovChains.Convergence.Basic
import all MarkovChains.Convergence.Contraction
import all MarkovChains.LargeNumbers.SecondMoment
import all MarkovChains.LargeNumbers.TransitionCount
import all MarkovChains.Period.Basic
import all MarkovChains.PerronFrobenius.Basic
import all MarkovChains.Reversible.Basic
import all MarkovChains.Stationary.Basic
import all NetSciConnectivity
import all NetworkScience
import all NetworkScience.ForMathlib.Algebra.BigOperators.DyadSum
import all NetworkScience.ForMathlib.Algebra.BigOperators.FinPairs
import all NetworkScience.ForMathlib.Algebra.BigOperators.Sym2
import all NetworkScience.ForMathlib.Analysis.GeneralizedIterativeScaling
import all NetworkScience.ForMathlib.Combinatorics.ClassCount
import all NetworkScience.ForMathlib.Combinatorics.Pairing
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.EdgeIndicators
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.SupEdge
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.Switching
import all NetworkScience.ForMathlib.Data.Multiset.MapEq
import all NetworkScience.ForMathlib.Data.Nat.DigitsUnique
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Irreducible
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Spectrum
import all NetworkScience.ForMathlib.MeasureTheory.Integral.Dirichlet
import all NetworkScience.ForMathlib.Order.EventuallyConst
import all NetworkScience.ForMathlib.Order.LargestSubset
import all NetworkScience.ForMathlib.Probability.Bernstein
import all NetworkScience.ForMathlib.Probability.Binomial
import all NetworkScience.ForMathlib.Probability.ChiSquared
import all NetworkScience.ForMathlib.Probability.FiniteExponentialFamily
import all NetworkScience.ForMathlib.Probability.MarkovPath
import all NetworkScience.ForMathlib.Probability.Poisson
import all NetworkScience.ForMathlib.Probability.PoissonSplitting
import all NetworkScience.ForMathlib.Probability.SetBernoulli
import all NetworkScience.Multigraph.Basic
import all NetworkScience.Multigraph.Blocks
import all NetworkScience.Multigraph.Configuration
import all NetworkScience.Multigraph.Directed
import all NetworkScience.Partition.Basic
import all Tong2010.Basic.Combinatorics.SimpleGraph.Perron
import all Tong2010.Basic.LinearAlgebra.PerronRoot
import all Tong2010.Defs
import all Tong2010.Experiments.Bipartite
import all Tong2010.Experiments.Hits
import all Tong2010.External.Chakrabarti2008.Sir
import all Tong2010.External.Chakrabarti2008.Sis
import all Tong2010.External.Kleinberg1999.Iterate
import all Tong2010.NetShield.Counterexamples
import all Tong2010.NetShield.Exhaustive
import all Tong2010.NetShield.Greedy
import all Tong2010.NetShield.Programs
import all Tong2010.NetShield.Times
import all Tong2010.ShieldValue.Approximation
import all Tong2010.ShieldValue.Basic
import all Tong2010.Solution
import all Tong2010.Vulnerability.FirstEigenvalue
import all Tong2010.Vulnerability.Paths
import all Tong2010.Vulnerability.Threshold

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses, whether proved there or, in a conditional formalization,
assumed as hypotheses of its statement. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every result to `.lake/route_deps.tsv`: the other
results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at results, together with the TeX label that the result's docstring
names in backticks. `route_check.py` (in the skill's `scripts/`) compares these routes with the
results that the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

Keep one `import all` line per module of the libraries, each on its own line: a module that is
missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them. The CI template checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  [("chakrabarti2008:thm3", ``External.Chakrabarti2008.exponential_decay),
   ("chakrabarti2008:thm2", ``External.Chakrabarti2008.lingers),
   ("chakrabarti2008:sir-below", ``External.Chakrabarti2008.sir_below),
   ("chakrabarti2008:sir-above", ``External.Chakrabarti2008.sir_above),
   ("kleinberg1999:thm3.2", ``External.Kleinberg1999.tendsto_iterate)]

/-- The results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("fn1", ``Tong2010.unique_eigenvalue_of_largest_modulus),
   ("table1:u", ``Tong2010.first_eigenpair),
   ("sec3.2:threshold", ``Tong2010.epidemic_threshold),
   ("sec3.2:extinguished", ``Tong2010.quickly_extinguished),
   ("sec3.2:larger", ``Tong2010.epidemic_of_larger_vulnerability),
   ("sec3.2:paths", ``Tong2010.paths),
   ("sec3.2:loops", ``Tong2010.loops),
   ("sec4:approximation", ``Tong2010.shield_value_approximates),
   ("sec4:intuition", ``Tong2010.shield_value_intuition),
   ("fn2", ``Tong2010.com_eigs_not_com_eval),
   ("fn3", ``Tong2010.card_edgeSet_induce_le),
   ("sec5.1:com-eigs", ``Tong2010.com_eigs),
   ("sec5.1:years", ``Tong2010.com_eigs_time),
   ("sec5.1:com-eval-cost", ``Tong2010.com_eval),
   ("sec5.1:months", ``Tong2010.com_eval_time),
   ("sec5.2:individual", ``Tong2010.shieldValue_singleton),
   ("sec5.2:greedy", ``Tong2010.shieldValue_insert),
   ("sec5.2:exclude", ``Tong2010.score_nonneg),
   ("alg:1", ``Tong2010.net_shield),
   ("sec6.1:bipartite", ``Tong2010.bipartite_matrix),
   ("sec6.2.2:immunization", ``Tong2010.immunization),
   ("sec6.2.2:strength", ``Tong2010.normalized_strength),
   ("sec6.2.2:individual", ``Tong2010.shieldValue_singleton_le_iff),
   ("fn6", ``Tong2010.sir_threshold),
   ("fn7", ``Tong2010.hits_eq_eigs),
   ("fn7:bipartite", ``Tong2010.hits_ne_eigs),
   ("sec8:linear", ``Tong2010.net_shield_cost),
   ("sec8:optimal", ``Tong2010.net_shield_not_optimal),
   ("chakrabarti2008:thm3", ``External.Chakrabarti2008.exponential_decay),
   ("chakrabarti2008:thm2", ``External.Chakrabarti2008.lingers),
   ("chakrabarti2008:sir-below", ``External.Chakrabarti2008.sir_below),
   ("chakrabarti2008:sir-above", ``External.Chakrabarti2008.sir_above),
   ("kleinberg1999:thm3.2", ``External.Kleinberg1999.tendsto_iterate)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Tong2010/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``Tong2010Challenge.first_eigenpair,
   ``Tong2010Challenge.unique_eigenvalue_of_largest_modulus,
   ``Tong2010Challenge.epidemic_threshold,
   ``Tong2010Challenge.quickly_extinguished,
   ``Tong2010Challenge.epidemic_of_larger_vulnerability,
   ``Tong2010Challenge.immunization,
   ``Tong2010Challenge.paths,
   ``Tong2010Challenge.loops,
   ``Tong2010Challenge.shield_value_approximates,
   ``Tong2010Challenge.shield_value_intuition,
   ``Tong2010Challenge.nonempty_eigenSolver,
   ``Tong2010Challenge.com_eigs,
   ``Tong2010Challenge.com_eval,
   ``Tong2010Challenge.com_eigs_not_com_eval,
   ``Tong2010Challenge.net_shield,
   ``Tong2010Challenge.net_shield_cost,
   ``Tong2010Challenge.net_shield_not_optimal]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `Tong2010` (`Basic/`, `External/`,
the paper's library and the Solution), but not the Challenge, or of a library that this repository
requires beyond Mathlib. -/
meta def isLibraryModule (m : Name) : Bool :=
  m != `Tong2010.Challenge &&
    [`Tong2010, `NetSciConnectivity, `NetworkScience, `MarkovChains].any (·.isPrefixOf m)

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
