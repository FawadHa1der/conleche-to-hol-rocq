(** A pi_* wrapper temporarily clears the flag while preserving the
    active and saved frontiers. The four slice wrappers first perform
    their conditional low-pool copy. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLBceState AguaLArenaMemory AguaLArenaPool AguaLArenaWriteRecordValue
  AguaLProtectedArray AguaLProtectedControlCell AguaLFrontIdGet
  AguaLPendingSliceBypass AguaLPendingSliceCursor AguaLPendingSliceFrontier
  AguaCheckerSourceProgram AguaCheckerSourcePart039 AguaCheckerSourcePart040.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLBceState AguaLArenaMemory AguaLArenaPool AguaLArenaWriteRecordValue
  AguaLProtectedArray AguaLProtectedControlCell AguaLFrontIdGet
  AguaLPendingSliceBypass AguaLPendingSliceCursor AguaLPendingSliceFrontier.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSliceBrackets.
Local Notation P := AguaCheckerSourceProgram.
Definition helpers f := existsb (String.eqb f)
  ["app_find";"app_push";"bvar_find";"bvar_push";"const_find";"const_push";"der_b";
   "forall_find";"forall_push";"fvar_find";"fvar_push";"imax_find";"imax_push";
   "intern_app";"intern_bvar";"intern_const";"intern_forall";"intern_fvar";
   "intern_imax";"intern_lam";"intern_letE";"intern_lit";"intern_lit_str";
   "intern_ls";"intern_max";"intern_nanon";"intern_nnum";"intern_nstr";
   "intern_param";"intern_proj";"intern_sort";"intern_succ";"intern_zero";
   "lam_find";"lam_push";"letE_find";"letE_push";"limbs_eq";"lit_find";
   "lit_find_str";"lit_hash";"lit_match";"lit_match_str";"lit_push";"lit_push_str";
   "ls_find";"ls_match";"ls_push";"max_find";"max_push";"mk_app";"mk_forall";
   "mk_lam";"mk_let";"mk_proj";"nanon_find";"nanon_push";"nnum_find";
   "nnum_push";"nstr_find";"nstr_match";"nstr_push";"param_find";"param_push";
   "proj_find";"proj_push";"sort_find";"sort_push";"succ_find";"succ_push";
   "zero_find";"zero_push"].
Lemma cell : ControlClosed (W 0) helpers P.
Proof. apply control_program_closed. vm_compute. reflexivity. Qed.
Lemma saved : ArrayClosed 62 helpers P.
Proof. apply array_program_closed. vm_compute. reflexivity. Qed.
Definition pi f := existsb (String.eqb f)
  ["pi_app";"pi_bvar";"pi_const";"pi_forall";"pi_fvar";"pi_imax";"pi_lam";"pi_let";
   "pi_lit";"pi_lit_str";"pi_ls";"pi_max";"pi_nanon";"pi_nnum";"pi_nstr";
   "pi_param";"pi_proj";"pi_sort";"pi_succ";"pi_zero"].
Definition tail out name args :=
  Seq (Assign out (Ld64 1 (Const (W 1))))
    (Seq (St64 1 (Const (W 1)) (Const (W 0)))
      (Seq (Call [Datatypes.S out] name args)
        (Seq (St64 1 (Const (W 1)) (Var out)) (Return [Var (Datatypes.S out)])))).
Inductive Bracket : stmt -> Prop :=
  | Bare out name args : helpers name = true -> Bracket (tail out name args)
  | Copy loc out name args : helpers name = true -> Bracket (bracket loc out name args).
Lemma pinned name fd : pi name = true -> lookup P name = Some fd -> Bracket (body fd).
Proof.
  intros Pick Lookup. unfold pi in Pick.
  apply existsb_exists in Pick as [f [Names Equal]]. apply String.eqb_eq in Equal. subst name.
  cbn [List.In] in Names. repeat destruct Names as [<-|Names]; try contradiction.
  - change (Some AguaCheckerSourceFn1265 = Some fd) in Lookup. injection Lookup as Eq. subst fd.
    apply Bare. reflexivity.
  - change (Some AguaCheckerSourceFn1267 = Some fd) in Lookup. injection Lookup as Eq. subst fd.
    apply Bare. reflexivity.
  - change (Some AguaCheckerSourceFn1268 = Some fd) in Lookup. injection Lookup as Eq. subst fd.
    apply Bare. reflexivity.
  - change (Some AguaCheckerSourceFn1271 = Some fd) in Lookup. injection Lookup as Eq. subst fd.
    apply Bare. reflexivity.
  - change (Some AguaCheckerSourceFn1272 = Some fd) in Lookup. injection Lookup as Eq. subst fd.
    apply Bare. reflexivity.
  - change (Some AguaCheckerSourceFn1273 = Some fd) in Lookup. injection Lookup as Eq. subst fd.
    apply Bare. reflexivity.
  - change (Some AguaCheckerSourceFn1274 = Some fd) in Lookup. injection Lookup as Eq. subst fd.
    apply Bare. reflexivity.
  - change (Some AguaCheckerSourceFn1275 = Some fd) in Lookup. injection Lookup as Eq. subst fd.
    apply Bare. reflexivity.
  - change (Some AguaCheckerSourceFn1276 = Some fd) in Lookup. injection Lookup as Eq. subst fd.
    apply Copy. reflexivity.
  - change (Some AguaCheckerSourceFn1277 = Some fd) in Lookup. injection Lookup as Eq. subst fd.
    apply Copy. reflexivity.
  - change (Some AguaCheckerSourceFn1278 = Some fd) in Lookup. injection Lookup as Eq. subst fd.
    apply Copy. reflexivity.
  - change (Some AguaCheckerSourceFn1279 = Some fd) in Lookup. injection Lookup as Eq. subst fd.
    apply Bare. reflexivity.
  - change (Some AguaCheckerSourceFn1280 = Some fd) in Lookup. injection Lookup as Eq. subst fd.
    apply Bare. reflexivity.
  - change (Some AguaCheckerSourceFn1281 = Some fd) in Lookup. injection Lookup as Eq. subst fd.
    apply Bare. reflexivity.
  - change (Some AguaCheckerSourceFn1282 = Some fd) in Lookup. injection Lookup as Eq. subst fd.
    apply Copy. reflexivity.
  - change (Some AguaCheckerSourceFn1283 = Some fd) in Lookup. injection Lookup as Eq. subst fd.
    apply Bare. reflexivity.
  - change (Some AguaCheckerSourceFn1284 = Some fd) in Lookup. injection Lookup as Eq. subst fd.
    apply Bare. reflexivity.
  - change (Some AguaCheckerSourceFn1289 = Some fd) in Lookup. injection Lookup as Eq. subst fd.
    apply Bare. reflexivity.
  - change (Some AguaCheckerSourceFn1291 = Some fd) in Lookup. injection Lookup as Eq. subst fd.
    apply Bare. reflexivity.
  - change (Some AguaCheckerSourceFn1292 = Some fd) in Lookup. injection Lookup as Eq. subst fd.
    apply Bare. reflexivity.
Qed.
Lemma missing k name args s vs t : lookup P name = None ->
  invoke P (exec P k) name args s = Ok (vs,t) -> False.
Proof. intros Find Run. unfold invoke in Run. rewrite Find in Run. discriminate. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke set64 ld64 W U X64Words.eqb bound.
Definition tick m f := set64 m (tier0 1) (W 1) f.
Lemma tick_top m f : poolTop (tick m f) = poolTop m.
Proof.
  unfold poolTop,tick. apply read_word_set64_index. intro Eq. exact (apart (eq_sym Eq)).
Qed.
Lemma tick_saved m f : poolSavedTop (tick m f) = poolSavedTop m.
Proof. unfold tick,poolSavedTop. apply read_word_set64_other. discriminate. Qed.
Lemma helper k f args s vs t :
  helpers f = true -> invoke P (exec P k) f args s = Ok (vs,t) ->
  poolTop (heap t) = poolTop (heap s) /\ poolSavedTop (heap t) = poolSavedTop (heap s).
Proof.
  intros Chosen Run. split.
  - exact (call_control_preserved _ _ _ _ _ _ _ _ _ cell Chosen Run).
  - unfold poolSavedTop,readWord.
    rewrite (call_array_preserved _ _ _ _ _ _ _ _ _ saved Chosen Run (tier0 62) eq_refl).
    reflexivity.
Qed.
Lemma suffix k out f args s r t :
  helpers f = true -> step P (exec P k) (tail out f args) s = Ok (r,t) ->
  Valid (heap s) -> Valid (heap t).
Proof.
  intros Chosen Run Good.
  unfold tail in Run. cbn [step evalE bind] in Run.
  destruct (ld64 (heap s) (tier0 1) (W 1)) as [w|err] eqn:Read;
    cbn [step evalE bind setLoc heap locals Nat.eqb] in Run; [|discriminate].
  pose proof (front_id_ld64 _ _ _ _ Read) as Same. change (Flag (heap s) = w) in Same. subst w.
  destruct (bound (W 1) (words (heap s) (tier0 1))) eqn:Room;
    cbn [step evalE bind] in Run; [|discriminate].
  destruct (bind_ok Run) as [[sig a] [DoCall More]].
  destruct (bind_ok DoCall) as [xs [_ Next]].
  destruct (bind_ok Next) as [[vs b] [Called Last]]. injection Last as N End. subst sig a.
  pose proof (helper _ _ _ _ _ _ Chosen Called) as [Top Saved].
  change (poolTop (heap b) = poolTop (tick (heap s) (W 0))) in Top.
  change (poolSavedTop (heap b) = poolSavedTop (tick (heap s) (W 0))) in Saved.
  rewrite tick_top in Top. rewrite tick_saved in Saved.
  assert (Old : locals (setLocs b [Datatypes.S out] vs) out = Flag (heap s)).
  { rewrite setLocs_out by (intros [Bad|[]]; exact (Nat.neq_succ_diag_l _ Bad)).
    rewrite (@invoke_locals _ _ _ _ _ _ _ Called). cbn [setHeap setLoc locals].
    rewrite Nat.eqb_refl. reflexivity. }
  change (step P (exec P k)
    (Seq (St64 1 (Const (W 1)) (Var out)) (Return [Var (Datatypes.S out)]))
    (setLocs b [Datatypes.S out] vs) = Ok (r,t)) in More.
  cbn [step evalE evalArgs bind] in More. rewrite Old,setLocs_heap in More.
  destruct (bound (W 1) (words (heap b) (tier0 1))) eqn:Inside;
    cbn [bind evalE evalArgs step] in More; [|discriminate].
  injection More as Signal Final. subst t.
  change (Valid (tick (heap b) (Flag (heap s)))).
  refine (AguaLPendingSliceFrontier.frame _ _ _ _ _ Good).
  - rewrite tick_top. exact Top.
  - unfold Flag at 1. unfold tick. exact (read_word_here _ _ _ _ Inside).
  - rewrite tick_saved. exact Saved.
Qed.
Lemma prepare_copy k loc s sig t :
  step P (exec P k) (prepare loc) s = Ok (sig,t) ->
  PoolSmall (heap s) -> Valid (heap s) -> sig = Normal /\ Valid (heap t).
Proof.
  intros Run Small Good. cbn [prepare step evalC evalCmp evalE evalArgs bind] in Run.
  destruct (X64Words.eqb _ (W 0)); cbn [negb bind] in Run.
  - injection Run as N Last. subst sig t. exact (conj eq_refl Good).
  - destruct (invoke P (exec P k) "pool_copy0" [locals s loc;locals s (Datatypes.S loc)] s)
      as [[vs mid]|err] eqn:CopyAt;cbn [bind] in Run; [|discriminate].
    injection Run as N Last. subst sig t.
    exact (conj eq_refl (AguaLPendingSliceFrontier.copy _ _ _ _ _ _ CopyAt Small Good)).
Qed.
Theorem wrapper k name args s vs t :
  pi name = true -> invoke P (exec P k) name args s = Ok (vs,t) ->
  PoolSmall (heap s) -> Valid (heap s) -> Valid (heap t).
Proof.
  intros Pick Run Small Good.
  destruct (lookup P name) as [fd|] eqn:Find.
  - destruct (@invoke_body _ _ _ _ _ _ _ _ Find Run) as (r & u & Body & _ & End).
    subst t. change (Valid (heap u)). destruct k as [|k]; [rewrite exec_zero in Body;discriminate|].
    rewrite exec_unroll in Body.
    remember (body fd) as c eqn:Eq in Body.
    pose proof (pinned _ _ Pick Find) as Ready. rewrite <- Eq in Ready.
    destruct Ready as [o f es Chosen|loc o f es Chosen].
    + exact (suffix _ _ _ _ _ _ _ Chosen Body Good).
    + unfold bracket in Body. cbn [step] in Body.
      destruct (bind_ok Body) as [[sig mid] [Prep More]].
      destruct (prepare_copy k loc _ _ _ Prep Small Good) as [N ValidMid]. subst sig.
      exact (suffix k o f es mid r u Chosen More ValidMid).
  - exact (False_rect _ (missing _ _ _ _ _ _ Find Run)).
Qed.
End AguaLPendingSliceBrackets.
Print Assumptions AguaLPendingSliceBrackets.cell AguaLPendingSliceBrackets.saved
  AguaLPendingSliceBrackets.pinned AguaLPendingSliceBrackets.suffix
  AguaLPendingSliceBrackets.wrapper.
