(** Follow both actual interner bodies and both lookup outcomes. Only
    a miss on the scratch branch can add a scratch row. The hash and both
    find procedures leave the original memory available to the push. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaPool AguaLReadOnlyCalls AguaLArenaUniverseListInternCode
  AguaLPendingPinPushes AguaLPendingHighRows
  AguaCheckerSourceProgram AguaLPendingSliceIntern AguaLPendingWorkerInternerFrame
  AguaLPendingPinFootprint AguaLPendingWorkerPoolPayload AguaLEnvPromoteCv.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaPool AguaLReadOnlyCalls AguaLArenaUniverseListInternCode
  AguaLPendingPinPushes AguaLPendingHighRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingHighIntern.
Local Notation P := AguaCheckerSourceProgram.

Module I := AguaLPendingSliceIntern.
Module H := AguaLPendingWorkerPoolPayload.
Module J := AguaLPendingWorkerInternerFrame.
Module F := AguaLPendingPinFootprint.
Local Opaque AguaCheckerSourceProgram W U.
Local Opaque exec invoke ld64 X64Words.eqb.
Local Ltac reduce H :=
  cbn [step evalC evalCmp evalE evalArgs bind heap locals localsInit nth
    setLocs setLoc Nat.eqb hd tl negb] in H.
Local Ltac take_call H answers mid Run :=
  lazymatch type of H with
  | context [invoke ?p ?cont ?name ?args ?st] =>
    destruct (invoke p cont name args st) as [[answers mid]|] eqn:Run;
      [|discriminate H]
  end.
Local Ltac hit H :=
  lazymatch type of H with
  | context [X64Words.eqb ?v (W 0)] =>
    destruct (X64Words.eqb v (W 0));reduce H
  end.
Lemma pair c reader pb sb k o n s vs t :
  lookup P (J.intern c) = Some (exactUniverseListIntern "lit_hash" reader (procedure c) pb sb) ->
  I.readers reader = true -> Family c ->
  invoke P (exec P k) (J.intern c) [o;n] s = Ok (vs,t) ->
  Inside (heap s) o n -> H.Bounded (heap s) -> H.Bounded (heap t).
Proof.
  intros Code Read Kind Run Fresh Before.
  destruct (@invoke_body _ _ _ _ _ _ _ _ Code Run) as (r & last & Body & _ & End).
  subst t. destruct k as [|k]; [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body.
  unfold exactUniverseListIntern,universeListInternBody,universeListInternHash,
    universeListInternTail,universeListScratch,universeListFindCall,universeListHit,
    universeListOpen,universeListPushCall,universeListReturn in Body.
  cbn [body] in Body. reduce Body.
  take_call Body hv hashed Hash. destruct (I.hash _ _ _ _ _ _ Hash) as [Eq Bound].
  subst hashed. reduce Body.
  take_call Body lv low Find. pose proof (read_only_call _ _ _ _ _ _ _ _ I.read_closed Read Find) as Same.
  subst low. reduce Body. hit Body.
  2: { injection Body as _ End. subst last. exact Before. }
  destruct (ld64 (heap s) (tier0 1) (W 1)) as [mode|err] eqn:Mode;
    reduce Body; [|discriminate].
  destruct (X64Words.eqb mode (W 0)) eqn:Off; reduce Body.
  - apply X64Words.eqb_spec in Off. subst mode.
    take_call Body pv pushed Push. reduce Body. injection Body as _ End. subst last.
    exact (persistent c k o n _ _ _ pv pushed Kind Push Before).
  - take_call Body sv high FindS.
    pose proof (read_only_call _ _ _ _ _ _ _ _ I.read_closed Read FindS) as Same.
    subst high. reduce Body. hit Body.
    + take_call Body pv pushed Push. reduce Body. injection Body as _ End. subst last.
      exact (scratch c k o n _ _ _ pv pushed Kind Push Fresh Before).
    + injection Body as _ End. subst last. exact Before.
Qed.

Lemma invoke_pair c k o n s vs t :
  Family c ->
  invoke P (exec P k) (J.intern c) [o;n] s = Ok (vs,t) ->
  Inside (heap s) o n -> H.Bounded (heap s) -> H.Bounded (heap t).
Proof.
  intros [Eq|Eq]; subst c.
  - exact (pair CLevels "ls_find" _ _ _ _ _ _ _ _ I.internU eq_refl (or_introl eq_refl)).
  - exact (pair CLit "lit_find" _ _ _ _ _ _ _ _ I.internL eq_refl (or_intror eq_refl)).
Qed.
Lemma invoke_other c k values s vs t :
  J.valid c = true -> c <> CLevels -> c <> CLit ->
  invoke P (exec P k) (J.intern c) values s = Ok (vs,t) ->
  NoChange (heap s) (heap t).
Proof.
  intros Valid Lists Lits Run.
  pose proof (J.frame c _ _ _ _ _ Valid Run) as Frame.
  exact (conj (conj (other _ _ _ _ Frame Lists) (other _ _ _ _ Frame Lits))
    (F.top _ _ _ Frame)).
Qed.
Theorem run_pair c k o n m vs t :
  Family c -> run P k (J.intern c) [o;n] m = Ok (vs,t) ->
  Inside m o n -> H.Bounded m -> H.Bounded t.
Proof.
  intros Kind Run.
  exact (invoke_pair c k o n (State m (localsInit [])) vs (State t (localsInit []))
    Kind (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run)).
Qed.
End AguaLPendingHighIntern.
