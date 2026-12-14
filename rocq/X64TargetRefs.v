(** Check a block against its short list of referenced labels. The global
    trie is needed only for the references, once per listed pair. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64 X64Parse X64SizedImage X64LinkedBlocks
  X64LabelIndex X64IndexedSymbols X64IndexedBlocks.
Import X64Words X64 X64Parse X64SizedImage X64LinkedBlocks
  X64LabelIndex X64IndexedSymbols X64IndexedBlocks.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64TargetRefs.

Definition refOK (t : table) (r : string * Z) : bool :=
  match get (fst r) t with
  | Some z => Z.eqb z (snd r)
  | None => false
  end.

Definition refsOK (t : table) (rs : list (string * Z)) : bool :=
  match get EmptyString t with
  | Some _ => false
  | None => forallb (refOK t) rs
  end.

Definition branchCovered (start : Z) (symbols : string -> word)
    (rs : list (string * Z)) (name : string) : bool :=
  match List.find (fun r => String.eqb (fst r) name) rs with
  | Some (_,delta) => eqb (symbols name) (W (start + delta))
  | None => false
  end.

Definition directiveCovered start symbols rs (nonbranch : bool) d :=
  match d with
  | Label _ => true
  | Instruction op =>
      match op with
      | Jump name | JumpIf _ name | Call name => branchCovered start symbols rs name
      | _ => nonbranch
      end
  end.

Definition covered (start : Z) (b : block) (rs : list (string * Z)) : bool :=
  let symbols := localTargets b in
  let nonbranch := eqb (symbols EmptyString) (W (-1)) in
  forallb (directiveCovered start symbols rs nonbranch) (sourceBlock b).

Lemma refs_lookup t rs : refsOK t rs = true ->
  get EmptyString t = None /\ forall name z, In (name,z) rs -> get name t = Some z.
Proof.
  unfold refsOK. destruct (get EmptyString t); [discriminate|].
  intro AllRefs. split; [reflexivity|]. intros name z Member.
  apply forallb_forall with (x := (name,z)) in AllRefs; [|exact Member].
  unfold refOK in AllRefs. cbn [fst snd] in AllRefs.
  destruct (get name t) as [actual|]; [|discriminate].
  apply Z.eqb_eq in AllRefs. now subst actual.
Qed.

Lemma branch_agrees start t symbols rs name :
  (forall key z, In (key,z) rs -> get key t = Some z) ->
  branchCovered start symbols rs name = true ->
  (match get name t with Some _ => true | None => false end) &&
    eqb (symbols name) (indexedLabels start t name) = true.
Proof.
  intro Lookup. unfold branchCovered.
  destruct (List.find (fun r => String.eqb (fst r) name) rs) as [[key delta]|] eqn:Found;
    [|discriminate].
  apply List.find_some in Found as [Member Same].
  cbn [fst] in Same. apply String.eqb_eq in Same. subst key.
  unfold indexedLabels. rewrite (Lookup name delta Member). exact (fun H => H).
Qed.

Theorem covered_targets start t b rs :
  covered start b rs = true -> refsOK t rs = true -> targetsOK start t b = true.
Proof.
  intros Cover Refs. destruct (refs_lookup t rs Refs) as [Empty Lookup].
  unfold targetsOK. apply forallb_forall. intros [name|op] Member; [reflexivity|].
  unfold covered in Cover.
  apply forallb_forall with (x := Instruction op) in Cover; [|exact Member].
  assert (Other : eqb (localTargets b EmptyString) (W (-1)) = true ->
    eqb (localTargets b EmptyString) (indexedLabels start t EmptyString) = true).
  { unfold indexedLabels. rewrite Empty. exact (fun H => H). }
  destruct op; cbn [directiveCovered targetOK targetExists targetName] in Cover |- *;
    first [exact (Other Cover) | exact (branch_agrees start t (localTargets b) rs _ Lookup Cover)].
Qed.

End X64TargetRefs.
Print Assumptions X64TargetRefs.covered_targets.
