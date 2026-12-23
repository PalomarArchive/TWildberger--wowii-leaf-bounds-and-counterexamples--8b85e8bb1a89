/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Solution
public meta import Lean.Util.CollectAxioms

/-!
# Compile-Time Specification, Axiom, and Declaration-Skeleton Audit (`Audit.lean`)

Verifies at elaboration time that:
1. All ten public theorems in `Solution.lean`
   (`conjecture3`, `conjecture6`, `conjecture60`, `conjecture62`, `conjecture87`, `conjecture88`,
   `conjecture90`, `conjecture132`, `conjecture210`, and `conjecture214`) depend strictly on
   standard Lean axioms inside `{propext, Classical.choice, Quot.sound}` (`0` custom or unpermitted
   axioms, `0` proof placeholders, `0` compiler-trust tactics).
2. Every declaration segment in `Challenge.lean` from `@[expose] public section` through the end of
   the file appears byte-for-byte verbatim and in exact order inside `Solution.lean`.
-/

@[expose] public section

open Lean Elab Command

run_cmd do
  let targets : List Name := [
    ``WrittenOnTheWallII.GraphConjecture3.conjecture3,
    ``WrittenOnTheWallII.GraphConjecture6.conjecture6,
    ``WrittenOnTheWallII.GraphConjecture60.conjecture60,
    ``WrittenOnTheWallII.GraphConjecture62.conjecture62,
    ``WrittenOnTheWallII.GraphConjecture87.conjecture87,
    ``WrittenOnTheWallII.GraphConjecture88.conjecture88,
    ``WrittenOnTheWallII.GraphConjecture90.conjecture90,
    ``WrittenOnTheWallII.GraphConjecture132.conjecture132,
    ``WrittenOnTheWallII.GraphConjecture210.conjecture210,
    ``WrittenOnTheWallII.GraphConjecture214.conjecture214
  ]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in targets do
    let axioms ← collectAxioms thm
    for ax in axioms do
      if ax ∉ allowed then
        throwError m!"Disallowed axiom in {thm}: {ax}"
  let thisFile : System.FilePath := ⟨← getFileName⟩
  let baseDir : System.FilePath := thisFile.parent.getD ⟨"."⟩
  let chalSrc ← IO.FS.readFile (baseDir / "Challenge.lean")
  let solSrc ← IO.FS.readFile (baseDir / "Solution.lean")
  let startTag := "@[expose] public section"
  let stubSep := ":" ++ "= by\n  " ++ "sor" ++ "ry"
  match (chalSrc.splitOn startTag).drop 1, (solSrc.splitOn startTag).drop 1 with
  | [cBody], [sBody] =>
    let stubs := cBody.splitOn stubSep
    if stubs.length != 11 then
      throwError m!"Expected 10 challenge theorems (11 segments), found {stubs.length} segments"
    let mut cursor := sBody
    for idx in [:stubs.length] do
      let seg := stubs[idx]!
      if idx == 0 then
        if !(cursor.startsWith (seg ++ ":= by\n")) then
          throwError "Initial declaration prefix in Solution.lean diverges from Challenge.lean!"
        cursor := (cursor.drop (seg.length + ":= by\n".length)).toString
      else if idx + 1 < stubs.length then
        let needle := seg ++ ":= by\n"
        match cursor.splitOn needle with
        | _proofLine :: rest =>
          if rest.isEmpty then
            throwError m!"Missing declaration segment {idx} in Solution.lean!"
          cursor := String.intercalate needle rest
        | [] => throwError m!"Declaration segment {idx} missing in Solution.lean!"
      else
        if !(cursor.endsWith seg) then
          throwError "Trailing end-of-namespace block in Solution.lean diverges from Challenge.lean!"
  | _, _ =>
    throwError "Expected single `@[expose] public section` block in Challenge.lean and Solution.lean"

#check WrittenOnTheWallII.GraphConjecture3.conjecture3
#check WrittenOnTheWallII.GraphConjecture6.conjecture6
#check WrittenOnTheWallII.GraphConjecture60.conjecture60
#check WrittenOnTheWallII.GraphConjecture62.conjecture62
#check WrittenOnTheWallII.GraphConjecture87.conjecture87
#check WrittenOnTheWallII.GraphConjecture88.conjecture88
#check WrittenOnTheWallII.GraphConjecture90.conjecture90
#check WrittenOnTheWallII.GraphConjecture132.conjecture132
#check WrittenOnTheWallII.GraphConjecture210.conjecture210
#check WrittenOnTheWallII.GraphConjecture214.conjecture214
#print axioms WrittenOnTheWallII.GraphConjecture3.conjecture3
#print axioms WrittenOnTheWallII.GraphConjecture6.conjecture6
#print axioms WrittenOnTheWallII.GraphConjecture60.conjecture60
#print axioms WrittenOnTheWallII.GraphConjecture62.conjecture62
#print axioms WrittenOnTheWallII.GraphConjecture87.conjecture87
#print axioms WrittenOnTheWallII.GraphConjecture88.conjecture88
#print axioms WrittenOnTheWallII.GraphConjecture90.conjecture90
#print axioms WrittenOnTheWallII.GraphConjecture132.conjecture132
#print axioms WrittenOnTheWallII.GraphConjecture210.conjecture210
#print axioms WrittenOnTheWallII.GraphConjecture214.conjecture214
