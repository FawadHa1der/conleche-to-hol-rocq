(** Preserving the old IW prefix through straight-line writes to a fresh
    record. The checker also admits ordinary computation, including calls,
    between fields as long as it does not replace the record pointer. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingEnvPush AguaLPendingBasisWidth AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwRecPlan AguaLPendingIwRecCalls AguaLPendingBlockPrepare.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Import AguaLPendingIwPrefix AguaLPendingIwRecPlan AguaLPendingIwRecCalls AguaLPendingBlockPrepare.
Module AguaLPendingIwRecRecord.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add sub mul X64Words.eqb ld64 set64 bound.
Local Ltac reduce_body H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc setHeap Nat.eqb hd tl negb] in H.

Definition Field reg width c :=
  fits allowed c = true \/
  (exists value, c = St64 200 (Var reg) value) \/
  (exists z value, c = St64 200 (Binary BAdd (Var reg) (Const (W z))) value /\
                   0 <= z < width).

Lemma write_field k limit index value s sig t p :
  limit <= top (heap s) -> limit <= U p -> evalE index s = Ok p ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    (St64 200 index value) s = Ok (sig,t) ->
  Preserved limit (heap s) (heap t).
Proof.
  intros Old Fresh Read Run. cbn [step] in Run. rewrite Read in Run.
  cbn [bind] in Run. destruct (evalE value s) as [v|err]; cbn [bind] in Run; [|discriminate].
  destruct (bound p (words (heap s) (tier0 200))); [|discriminate].
  injection Run as Signal Last. subst t. exact (store _ _ _ v Old Fresh).
Qed.

Lemma one k limit reg width c s sig t :
  Ready (Datatypes.S k) -> Field reg width c ->
  limit <= top (heap s) -> limit <= U (locals s reg) ->
  U (locals s reg) + width < wordModulus ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) c s = Ok (sig,t) ->
  Preserved limit (heap s) (heap t).
Proof.
  intros IH [Ordinary|[(v & Eq)|(z & v & Eq & Range)]] Old Fresh Room Run.
  - exact (weaken _ _ _ Old (step_sound allowed _ IH _ _ _ _ Ordinary Run)).
  - subst c. exact (write_field k _ (Var reg) v s sig t _ Old Fresh eq_refl Run).
  - subst c. refine (write_field k _ (Binary BAdd (Var reg) (Const (W z))) v
      s sig t (add (locals s reg) (W z)) Old _ eq_refl Run).
    rewrite offset by lia. lia.
Qed.

Lemma fields k limit reg width code s sig t :
  Ready (Datatypes.S k) ->
  frame reg (append_code code Skip) = true -> Forall (Field reg width) code ->
  limit <= top (heap s) -> limit <= U (locals s reg) ->
  U (locals s reg) + width < wordModulus ->
  step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    (append_code code Skip) s = Ok (sig,t) ->
  Preserved limit (heap s) (heap t).
Proof.
  intro Ready0. revert s. induction code as [|c rest IH]; intros s Clean Good Old Fresh Room Run.
  - cbn [append_code step] in Run. injection Run as Flag Last. subst t.
    exact (weaken _ _ _ Old (refl _)).
  - cbn [append_code frame] in Clean. apply andb_true_iff in Clean as [Head Tail].
    apply Forall_cons_iff in Good as [First Later].
    cbn [append_code step] in Run.
    destruct (bind_ok Run) as [[flag mid] [Enter Leave]].
    destruct (keeps _ _ _ _ _ _ _ Head Enter) as [Signal Same]. subst flag.
    pose proof (one _ _ _ _ _ _ _ _ Ready0 First Old Fresh Room Enter) as Written.
    exact (join _ _ _ _ Written (IH mid Tail Later (proj1 Written)
      ltac:(rewrite Same; exact Fresh) ltac:(rewrite Same; exact Room) Leave)).
Qed.

End AguaLPendingIwRecRecord.
Print Assumptions AguaLPendingIwRecRecord.write_field
  AguaLPendingIwRecRecord.fields.
