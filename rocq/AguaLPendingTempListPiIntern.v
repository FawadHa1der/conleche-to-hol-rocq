(** Both memo hits leave the descriptors alone. Only an invocation of
    ls_push on a nonzero flag can insert a scratch descriptor. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLArenaUniverseListInternCode
  AguaLReadOnlyCalls AguaLProtectedArray AguaLProtectedControlCell
  AguaLPendingSliceIntern AguaLPendingTempListPiScratch AguaLPendingTempListPiAppend
  AguaLPendingTempListAfterTrace AguaLPendingTempListAfterFrontierInsert
  AguaLPendingSliceCapacity AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLArenaUniverseListInternCode
  AguaLReadOnlyCalls AguaLProtectedArray AguaLProtectedControlCell
  AguaLPendingTempListPiScratch.
Open Scope Z_scope.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiIntern.
Local Notation P := AguaCheckerSourceProgram.
Module B := AguaLPendingSliceIntern.
Module A := AguaLPendingTempListPiAppend.
Module T := AguaLPendingTempListAfterTrace.
Definition other f := (T.isolated f && negb (String.eqb f "intern_ls" || String.eqb f "ls_push")) ||
  String.eqb f "pool_alloc0".
Lemma protected : ArrayClosed 39 other P /\ ControlClosed (W 41) other P.
Proof. split;[apply array_program_closed|apply control_program_closed];vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U exec invoke ld64 X64Words.eqb.
Lemma other_rows k f args s vs t :
  other f = true -> invoke P (exec P k) f args s = Ok (vs,t) ->
  forall i o n, Pick (heap t) i o n -> Pick (heap s) i o n.
Proof.
  intros Select Run i o n Row. refine (A.frame _ _ _ _ _ _ _ Row).
  - exact (call_array_preserved _ _ _ _ _ _ _ _ _ (proj1 protected) Select Run
      (tierA (recordArray (constructorSchema CLevels)) (W 1)) eq_refl).
  - exact (call_control_preserved _ _ _ _ _ _ _ _ _ (proj2 protected) Select Run).
Qed.
Lemma unchanged k f args s vs t :
  T.isolated f = true -> invoke P (exec P k) f args s = Ok (vs,t) ->
  poolTop (heap t) = poolTop (heap s) /\ words (heap t) (Tiered 0 true) = words (heap s) (Tiered 0 true).
Proof.
  intros Select Run. split.
  - exact (proj1 (AguaLPendingTempListAfterFrontierInsert.unchanged _ _ _ _ _ _ Select Run)).
  - exact (call_array_preserved _ _ _ _ _ _ _ _ _ T.arrays Select Run (Tiered 0 true) eq_refl).
Qed.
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
Theorem result k o n s vs t :
  invoke P (exec P k) "intern_ls" [o;n] s = Ok (vs,t) ->
  forall i x y, Pick (heap t) i x y ->
  Pick (heap s) i x y \/ (x = o /\ y = n /\ Inserted k (heap s) i o n).
Proof.
  intros Run i x y Row.
  destruct (@invoke_body _ _ _ _ _ _ _ _ B.internU Run) as (r & last & Body & _ & End).
  subst t. destruct k as [|k]; [rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body.
  unfold exactUniverseListIntern,universeListInternBody,universeListInternHash,
    universeListInternTail,universeListScratch,universeListFindCall,universeListHit,
    universeListOpen,universeListPushCall,universeListReturn in Body.
  cbn [body] in Body. reduce Body.
  take_call Body hv hashed Hash. destruct (B.hash _ _ _ _ _ _ Hash) as [Eq Bound].
  subst hashed. reduce Body.
  take_call Body lv low Find.
  pose proof (read_only_call _ P k "ls_find" _ _ _ _ B.read_closed eq_refl Find) as Same.
  subst low. reduce Body. hit Body.
  2: { injection Body as _ End. subst last. left. exact Row. }
  destruct (ld64 (heap s) (tier0 1) (W 1)) as [mode|err] eqn:Mode;
    reduce Body; [|discriminate].
  destruct (X64Words.eqb mode (W 0)) eqn:Off; reduce Body.
  - take_call Body pv pushed Push. reduce Body. injection Body as _ End. subst last.
    destruct (A.push k (W 0) o n _ _ _ pv pushed (or_introl eq_refl) Push _ _ _ Row)
      as [Old|[Bad _]]; [left;exact Old|].
    exact (False_rect _ (B.one_ne_zero (eq_sym Bad))).
  - take_call Body sv high FindS.
    pose proof (read_only_call _ P k "ls_find" _ _ _ _ B.read_closed eq_refl FindS) as Same.
    subst high. reduce Body. hit Body.
    + take_call Body pv pushed Push. reduce Body. injection Body as _ End. subst last.
      destruct (A.push k (W 1) o n _ _ _ pv pushed (or_intror eq_refl) Push _ _ _ Row)
        as [Old|(_ & Index & X & Y)]; [left;exact Old|].
      right. refine (conj X (conj Y (conj Index (conj Bound (conj _ _))))).
      * exists mode. exact (conj Mode (proj1 (X64Words.eqb_false _ _) Off)).
      * exists k. do 5 eexists. split;[reflexivity|]. split;[|exact Push]. reflexivity.
    + injection Body as _ End. subst last. left. exact Row.
Qed.
End AguaLPendingTempListPiIntern.
Print Assumptions AguaLPendingTempListPiIntern.result
  AguaLPendingTempListPiIntern.other_rows AguaLPendingTempListPiIntern.unchanged.
