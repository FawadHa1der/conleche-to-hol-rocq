(** The fvar vector loop writes only at indices smaller than the
    allocated length. The spine opener may retry, resetting SPN's
    control at 136. Neither branch reclaims any earlier IW record. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwWrites
  AguaCheckerSourcePart016 AguaCheckerSourcePart038.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix.
Module AguaLPendingIwVectors.

Lemma fvar_code :
  lookup AguaCheckerSourceProgram "fvar_type_ds" = Some AguaCheckerSourceFn0540.
Proof. reflexivity. Qed.
Lemma open_code :
  lookup AguaCheckerSourceProgram "open_pis_at_fvars_f" = Some AguaCheckerSourceFn1229.
Proof. reflexivity. Qed.

Definition fill :=
  While (Compare AguaL.Ult (Var 3) (Var 1))
    (Seq (Call [4%nat] "fvar_type_d" [Ld64 200 (Binary BAdd (Var 0) (Var 3))])
    (Seq (St64 200 (Binary BAdd (Var 2) (Var 3)) (Var 4))
         (Assign 3 (Binary BAdd (Var 3) (Const (W 1)))))).
Definition vectorBody :=
  Seq (Call [2%nat] "iw_alloc" [Var 1])
  (Seq (Assign 3 (Const (W 0))) (Seq fill (Return [Var 2;Var 1]))).
Lemma vector_body : body AguaCheckerSourceFn0540 = vectorBody.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Lemma loop k limit s sig t :
  limit <= top (heap s) -> limit <= U (locals s 2%nat) ->
  U (locals s 2%nat) + U (locals s 1%nat) < wordModulus ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) fill s = Ok (sig,t) ->
  sig = Normal /\ Preserved limit (heap s) (heap t).
Proof.
  revert s. induction k as [|k IH]; intros s Bound Start Safe Body.
  all: unfold fill in Body; reduce_body Body.
  all: destruct (U (locals s 3%nat) <? U (locals s 1%nat)) eqn:Inside; reduce_body Body.
  2,4: injection Body as Signal Last; subst sig t;
       exact (conj eq_refl (weaken _ _ _ Bound (refl _))).
  all: destruct (ld64 (heap s) (tier0 200) (add (locals s 0%nat) (locals s 3%nat)))
    as [arg|err]; reduce_body Body; [|discriminate].
  all: rewrite invoke_from_run in Body.
  all: match type of Body with
  | context [run ?p ?n "fvar_type_d" ?args ?m] =>
      destruct (run p n "fvar_type_d" args m) as [[rs after]|err] eqn:Get;
        reduce_body Body; [|discriminate]
  end.
  all: destruct (bound (add (locals s 2%nat) (locals s 3%nat)) (words after (tier0 200)));
    reduce_body Body; [|discriminate].
  - rewrite exec_zero in Body. discriminate.
  - rewrite exec_unroll in Body. apply Z.ltb_lt in Inside.
    pose proof (U_range (locals s 2%nat)). pose proof (U_range (locals s 3%nat)).
    assert (Fresh : limit <= U (add (locals s 2%nat) (locals s 3%nat))).
    { rewrite add_unsigned,Z.mod_small by lia. lia. }
    pose proof (weaken _ _ _ Bound
      (quiet_run "fvar_type_d" _ _ _ _ _ eq_refl Get)) as First.
    pose proof (store limit after _ (hd (W 0) rs) (proj1 First) Fresh) as Write.
    match type of Body with
    | step _ _ _ ?mid = _ => specialize (IH mid)
    end.
    cbn [heap locals setHeap setLoc Nat.eqb] in IH.
    destruct (IH (proj1 Write) Start Safe Body) as [Done Rest].
    exact (conj Done (join _ _ _ _ First (join _ _ _ _ Write Rest))).
Qed.

Local Opaque fill.
Theorem vector k xs n m values t :
  run AguaCheckerSourceProgram k "fvar_type_ds" [xs;n] m = Ok (values,t) ->
  Grows m t.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ fvar_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & _ & Final).
  destruct k as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll,vector_body in Body. unfold vectorBody in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram k "iw_alloc" [n] m)
    as [[ptr next]|err] eqn:Alloc; reduce_body Body; [|discriminate].
  destruct (allocated _ _ _ _ _ Alloc) as (Grow & Base & Safe & Bump).
  assert (Start : top m <= U (hd (W 0) ptr)) by lia.
  assert (Room : U (hd (W 0) ptr) + U n < wordModulus) by lia.
  match type of Body with
  | context [step ?p ?e fill ?mid] =>
      destruct (step p e fill mid) as [[r after]|err] eqn:Walk;
        cbn [bind] in Body; [|discriminate];
      destruct (loop k (top m) mid r after (proj1 Grow) Start Room Walk)
        as [NormalEnd Kept]
  end.
  subst r. reduce_body Body. injection Body as Signal Last. subst last.
  apply (f_equal heap) in Final. cbn [heap] in Final. subst t.
  exact (join _ _ _ _ Grow Kept).
Qed.

(** Isolate the suffix shared by direct and fallback success. *)
Definition pack :=
  Seq (Call [6%nat] "iw_alloc" [Var 0])
  (Seq (Call [7%nat] "spn_to_iw" [Var 6;Var 3;Var 0])
  (Seq (St64 1 (Const (W 136)) (Var 3))
       (Return [Const (W 1);Var 6;Var 0;Var 5]))).
Definition opener :=
  Seq (Ite (Compare AguaL.Ne (Binary BShr (Var 2) (Const (W 63))) (Const (W 0)))
         (Stop (Const (W 0))) Skip)
  (Seq (Assign 3 (Ld64 1 (Const (W 136))))
  (Seq (Ite (Compare AguaL.Ult (Len64 144) (Var 3)) (Stop (Const (W 0))) Skip)
  (Seq (Call [4%nat;5%nat] "opf_go" [Var 0;Var 1;Var 2;Var 3;Const (W 0)])
  (Seq (Ite (Compare AguaL.Eq (Var 4) (Const (W 0)))
        (Seq (St64 1 (Const (W 136)) (Var 3))
        (Seq (Call [4%nat;5%nat] "opa_go" [Var 0;Var 1;Var 2])
          (Ite (Compare AguaL.Eq (Var 4) (Const (W 0)))
            (Seq (St64 1 (Const (W 136)) (Var 3))
               (Return [Const (W 0);Const (W 0);Const (W 0);Const (W 0)])) Skip)))
        Skip) pack)))).
Lemma opener_body : body AguaCheckerSourceFn1229 = opener.
Proof. reflexivity. Qed.

Lemma pack_frame k s sig t :
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) pack s = Ok (sig,t) ->
  Grows (heap s) (heap t).
Proof.
  intro Body. unfold pack in Body. reduce_body Body.
  rewrite invoke_from_run in Body.
  destruct (run AguaCheckerSourceProgram k "iw_alloc" [locals s 0%nat] (heap s))
    as [[ptr next]|err] eqn:Alloc; reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "spn_to_iw"
    [hd (W 0) ptr;locals s 3%nat;locals s 0%nat] next)
    as [[rs after]|err] eqn:Copy; reduce_body Body; [|discriminate].
  destruct (bound (W 136) (words after (tier0 1))); reduce_body Body; [|discriminate].
  injection Body as Signal Last. subst t. cbn [heap setHeap].
  destruct (allocated _ _ _ _ _ Alloc) as (Grow & Base & Safe & Bump).
  pose proof (AguaLPendingIwWrites.copied _ _ _ (top (heap s)) _ _ _ _ _ _
    AguaLPendingIwWrites.spn_loop Copy (proj1 Grow) ltac:(lia) ltac:(lia)) as Kept.
  eapply chain; [exact (join _ _ _ _ Grow Kept)|apply spn_top].
Qed.

Local Opaque pack.
Theorem opened k n expr flag m values t :
  run AguaCheckerSourceProgram k "open_pis_at_fvars_f" [n;expr;flag] m = Ok (values,t) ->
  Grows m t.
Proof.
  intro Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ open_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & _ & Final).
  apply (f_equal heap) in Final. cbn [heap] in Final. subst t.
  destruct k as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll,opener_body in Body. unfold opener in Body. reduce_body Body.
  match type of Body with
  | context [X64Words.eqb ?a (W 0)] =>
      destruct (X64Words.eqb a (W 0)); reduce_body Body; [|discriminate]
  end.
  destruct (ld64 m (tier0 1) (W 136)) as [saved|err]; reduce_body Body; [|discriminate].
  destruct (U (len64 m (tier0 144)) <? U saved); reduce_body Body; [discriminate|].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram k "opf_go" [n;expr;flag;saved;W 0] m)
    as [[first next]|err] eqn:Try; reduce_body Body; [|discriminate].
  pose proof (quiet_run "opf_go" _ _ _ _ _ eq_refl Try) as Start.
  destruct (X64Words.eqb (hd (W 0) first) (W 0)); reduce_body Body.
  2: { eapply chain; [exact Start|].
       match type of Body with
       | step _ _ pack ?s = _ => exact (pack_frame k s sig last Body)
       end. }
  destruct (bound (W 136) (words next (tier0 1))); reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  destruct (run AguaCheckerSourceProgram k "opa_go" [n;expr;flag]
      (set64 next (tier0 1) (W 136) saved))
    as [[second after]|err] eqn:Retry; reduce_body Body; [|discriminate].
  pose proof (chain _ _ _ (chain _ _ _ Start (spn_top next saved))
    (quiet_run "opa_go" _ _ _ _ _ eq_refl Retry)) as Middle.
  destruct (X64Words.eqb (hd (W 0) second) (W 0)); reduce_body Body.
  - destruct (bound (W 136) (words after (tier0 1))); reduce_body Body; [|discriminate].
    injection Body as Signal Last. subst last. exact (chain _ _ _ Middle (spn_top after saved)).
  - eapply chain; [exact Middle|].
    match type of Body with
    | step _ _ pack ?s = _ => exact (pack_frame k s sig last Body)
    end.
Qed.

End AguaLPendingIwVectors.
Print Assumptions AguaLPendingIwVectors.loop AguaLPendingIwVectors.vector
  AguaLPendingIwVectors.opened.
