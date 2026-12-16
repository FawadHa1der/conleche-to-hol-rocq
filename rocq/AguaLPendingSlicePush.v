(** Every successful persistent append in the original four writers
    adds exactly the caller's slice. Scratch appends are disjoint. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaMemory
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaAppend AguaLArenaAppendContracts
  AguaLArenaLiteralPushPrefix AguaLArenaLiteralPushCode
  AguaLArenaStringPushPrefix AguaLArenaStringPushCode
  AguaLArenaUniverseListPushPrefix AguaLArenaUniverseListPushCode
  AguaLArenaUniverseListReadCode AguaLArenaUniverseListReadLoop AguaLArenaHandleTagTable
  AguaLMapSource AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete
  AguaLPendingSliceRows AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaMemory
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaAppend AguaLArenaAppendContracts
  AguaLArenaLiteralPushPrefix AguaLArenaLiteralPushCode
  AguaLArenaStringPushPrefix AguaLArenaStringPushCode
  AguaLArenaUniverseListPushPrefix AguaLArenaUniverseListPushCode
  AguaLArenaUniverseListReadCode AguaLArenaUniverseListReadLoop AguaLArenaHandleTagTable
  AguaLMapSource AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete
  AguaLPendingSliceRows.
Open Scope Z_scope.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLPendingSlicePush.
Local Notation P := AguaCheckerSourceProgram.
Lemma codeL : lookup P "lit_push" = Some (completeLiteralPush (W 0)).
Proof. reflexivity. Qed.
Lemma codeS : lookup P "lit_push_str" = Some (completeLiteralPush (W 1)).
Proof. reflexivity. Qed.
Lemma codeN : lookup P "nstr_push" = Some completeStringPush.
Proof. reflexivity. Qed.
Lemma codeU : lookup P "ls_push" = Some (completeUniverseListPush arenaTagTable).
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram.
Definition tailL := Seq (Ite literalGrowCondition (mapS (lvF 6) (growCode 3 Fingerprint)) Skip)
  (Return [Var 5]).
Definition tailN := Seq (Ite stringGrowCondition (mapS (lvF 7) (growCode 36 Fingerprint)) Skip)
  (Return [Var 6]).
Definition tailU := Seq universeListPushColumn
  (Seq (Ite universeListGrowCondition (mapS (lvF 13) (growCode 40 Fingerprint)) Skip)
    (Return [Var 5])).
Lemma stableL : simple tailL = true.
Proof. vm_compute;reflexivity. Qed.
Lemma stableN : simple tailN = true.
Proof. vm_compute;reflexivity. Qed.
Lemma stableU : simple tailU = true.
Proof. vm_compute;reflexivity. Qed.
Section Proofs.
Variable mark : Form -> word -> word -> word -> Prop.
Lemma literals name kind k u o n h j s vs t :
  lookup P name = Some (completeLiteralPush kind) ->
  (u = W 0 \/ u = W 1) ->
  invoke P (exec P k) name [u;o;n;h;j] s = Ok (vs,t) ->
  (u = W 0 -> mark Lit (count (layout Lit) (heap s) (W 0)) o n) ->
  Good mark (heap s) -> Good mark (heap t).
Proof.
  intros Code Tier Run Fresh Before.
  destruct (@invoke_body _ _ _ _ _ _ _ _ Code Run) as [r [last [Body [_ End]]]].
  subst t. destruct k as [|k]; [discriminate|].
  change (step P (exec P k) (literalPushHead (literalPushInsert kind tailL))
    (State (heap s) (localsInit [u;o;n;h;j])) = Ok (r,last)) in Body.
  destruct (literal_push_prefix _ _ _ _ _ _ _ Body) as (mid & Equal & _ & _ & Room & Tail).
  refine (transfer mark (heap mid) (heap last) (standard _ _ _ _ _ stableL Tail) _).
  rewrite Equal. exact (AguaLPendingSliceRows.append mark (heap s) Lit u [kind;o;n;h] j h
    Tier Room eq_refl Fresh Before).
Qed.
Lemma names k u parent o n h j s vs t :
  (u = W 0 \/ u = W 1) ->
  invoke P (exec P k) "nstr_push" [u;parent;o;n;h;j] s = Ok (vs,t) ->
  (u = W 0 -> mark Nstr (count (layout Nstr) (heap s) (W 0)) o n) ->
  Good mark (heap s) -> Good mark (heap t).
Proof.
  intros Tier Run Fresh Before.
  destruct (@invoke_body _ _ _ _ _ _ _ _ codeN Run) as [r [last [Body [_ End]]]].
  subst t. destruct k as [|k]; [discriminate|].
  change (step P (exec P k) (stringPushHead (stringPushInsert tailN))
    (State (heap s) (localsInit [u;parent;o;n;h;j])) = Ok (r,last)) in Body.
  destruct (string_push_prefix _ _ _ _ _ _ Body) as (mid & Equal & _ & _ & Room & Tail).
  refine (transfer mark (heap mid) (heap last) (standard _ _ _ _ _ stableN Tail) _).
  rewrite Equal. exact (AguaLPendingSliceRows.append mark (heap s) Nstr u [parent;o;n;h] j h
    Tier Room eq_refl Fresh Before).
Qed.
Lemma levels k u o n h j s vs t :
  (u = W 0 \/ u = W 1) ->
  invoke P (exec P k) "ls_push" [u;o;n;h;j] s = Ok (vs,t) ->
  (u = W 0 -> mark Ls (count (layout Ls) (heap s) (W 0)) o n) ->
  Good mark (heap s) -> Good mark (heap t).
Proof.
  intros Tier Run Fresh Before.
  destruct (@invoke_body _ _ _ _ _ _ _ _ codeU Run) as [r [last [Body [_ End]]]].
  subst t. destruct k as [|k]; [discriminate|].
  change (step P (exec P k)
    (Seq (universeListReadPrefix arenaTagTable)
      (universeListPushHead (universeListPushInsert tailU)))
    (State (heap s) (localsInit [u;o;n;h;j])) = Ok (r,last)) in Body.
  destruct (universe_list_read_then P arenaTagTable k _ _ _ _ Body)
    as (a & Heap & _ & Frame & Rest).
  destruct (universe_list_push_prefix _ _ _ _ _ _ Rest)
    as (mid & Equal & _ & _ & _ & Room & Tail).
  refine (transfer mark (heap mid) (heap last) (standard _ _ _ _ _ stableU Tail) _).
  rewrite Heap,(Frame 0%nat ltac:(lia)) in Equal,Room.
  rewrite (Frame 1%nat ltac:(lia)),(Frame 2%nat ltac:(lia)),(Frame 3%nat ltac:(lia)),
    (Frame 4%nat ltac:(lia)) in Equal.
  rewrite Equal. exact (AguaLPendingSliceRows.append mark (heap s) Ls u [o;n;h] j h
    Tier Room eq_refl Fresh Before).
Qed.
End Proofs.
End AguaLPendingSlicePush.
Print Assumptions AguaLPendingSlicePush.literals AguaLPendingSlicePush.names
  AguaLPendingSlicePush.levels.
