(** A successful bound-zero guard takes the read-only path or runs
    the fallback between two concrete memo clears. Preserve the exact fuel
    used by each call and the result of the low-field read. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLArenaMemory
  AguaLArenaMemoLayout AguaLArenaMemoClearCode AguaLArenaMemoClearInvoke
  AguaLPendingValueCalls AguaCheckerSourceProgram AguaCheckerSourcePart000
  AguaCheckerSourcePart011 AguaCheckerSourcePart019 AguaCheckerSourcePart025
  AguaCheckerSourcePart029 AguaLReadOnlyCalls AguaCheckerSourcePart001
  AguaCheckerSourcePart003 AguaCheckerSourcePart004 AguaLPendingGuardCalls.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLArenaMemory
  AguaLArenaMemoLayout AguaLArenaMemoClearCode AguaLArenaMemoClearInvoke
  AguaLPendingValueCalls AguaLReadOnlyCalls AguaLPendingGuardCalls.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingBvarCalls.

Definition boundTable := MemoSchema 24 (W 24).
Lemma clear_code :
  lookup AguaCheckerSourceProgram "bm_clear" = Some (exactMemoClear boundTable).
Proof.
  change (lookup AguaCheckerSourceProgram "bm_clear" = Some AguaCheckerSourceFn0122).
  reflexivity.
Qed.
Lemma code : lookup AguaCheckerSourceProgram "bvar_b" = Some AguaCheckerSourceFn0129.
Proof. reflexivity. Qed.
Lemma memo_code : lookup AguaCheckerSourceProgram "bb_memo" = Some AguaCheckerSourceFn0054.
Proof. reflexivity. Qed.
Definition reads (name : string) := String.eqb name "der_bv".
Lemma closed : ReadOnlyClosed reads AguaCheckerSourceProgram.
Proof. apply read_only_program_closed. vm_compute. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram W U add ld64 invoke run X64Words.eqb memoClearMemory.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap negb] in H.

Lemma read_only k e m values t :
  run AguaCheckerSourceProgram k "der_bv" [e] m = Ok (values,t) -> t = m.
Proof.
  intro Call.
  exact (f_equal heap (read_only_call reads AguaCheckerSourceProgram k "der_bv" [e] _ _ _ closed eq_refl
    (from_run _ _ _ _ _ _ Call))).
Qed.

Definition Walk j e m t :=
  Cleared boundTable m /\
  exists values after,
    run AguaCheckerSourceProgram j "bb_go" [e;W 4000000000]
      (memoClearMemory boundTable m) = Ok (values,after) /\
    head_word values = W 0 /\
    Cleared boundTable after /\ t = memoClearMemory boundTable after.

Lemma memo k e m replies t :
  run AguaCheckerSourceProgram k "bb_memo" [e;W 4000000000] m = Ok (replies,t) ->
  head_word replies = W 0 ->
  exists j, k = Datatypes.S j /\ Walk j e m t.
Proof.
  intros Call Zero.
  destruct (@invoke_body _ _ _ _ _ _ _ _ memo_code (from_run _ _ _ _ _ _ Call))
    as (sig & last & Body & Values & Final).
  destruct k as [|j]; [discriminate Body|]. rewrite exec_unroll in Body.
  cbn [body AguaCheckerSourceFn0054] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram j "bm_clear" [] m)
    as [[r start]|err] eqn:Reset; reduce_body Body; [|discriminate Body].
  destruct (clear_call _ _ _ _ _ _ clear_code Reset) as [Same Before]. subst start.
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram j "bb_go" [e;W 4000000000]
    (memoClearMemory boundTable m)) as [[answers after]|err] eqn:Run;
    reduce_body Body; [|discriminate Body].
  rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
  destruct (run AguaCheckerSourceProgram j "bm_clear" [] after)
    as [[exit finish]|err] eqn:ResetEnd; reduce_body Body; [|discriminate Body].
  injection Body as Signal Last. subst sig last replies.
  change (State t (localsInit []) = State finish (localsInit [])) in Final.
  injection Final as Same. subst finish.
  destruct (clear_call _ _ _ _ _ _ clear_code ResetEnd) as [EndAt After].
  exists j. split; [reflexivity|]. split; [exact Before|].
  exists answers,after. exact (conj Run (conj Zero (conj After EndAt))).
Qed.

Definition Trace k e m t :=
  exists n fields,
    k = Datatypes.S n /\
    run AguaCheckerSourceProgram n "der_bv" [e] m = Ok (fields,m) /\
    ((head_word fields = W 0 /\ t = m) \/
     (head_word fields = W 32767 /\ exists j, n = Datatypes.S j /\ Walk j e m t)).

Theorem trace k e m t : Loose k e m t -> Trace k e m t.
Proof.
  intros (replies & Call & Zero).
  destruct (@invoke_body _ _ _ _ _ _ _ _ code (from_run _ _ _ _ _ _ Call))
    as (sig & last & Body & Values & Final).
  destruct k as [|n]; [discriminate Body|]. rewrite exec_unroll in Body.
  cbn [body AguaCheckerSourceFn0129] in Body. reduce_body Body.
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run AguaCheckerSourceProgram n "der_bv" [e] m)
    as [[fields after]|err] eqn:Read; reduce_body Body; [|discriminate Body].
  pose proof (read_only _ _ _ _ _ Read) as Same. subst after.
  exists n,fields. split; [reflexivity|]. split; [exact Read|].
  destruct (X64Words.eqb (hd (W 0) fields) (W 32767)) eqn:Sat; reduce_body Body.
  - rewrite invoke_from_run in Body. cbn [heap setLoc] in Body.
    destruct (run AguaCheckerSourceProgram n "bb_memo" [e;W 4000000000] m)
      as [[answers finish]|err] eqn:Run; reduce_body Body; [|discriminate Body].
    injection Body as Signal Last. subst sig last replies.
    change (State t (localsInit []) = State finish (localsInit [])) in Final.
    injection Final as Same. subst finish.
    right. split; [apply X64Words.eqb_spec; exact Sat|].
    exact (memo _ _ _ _ _ Run Zero).
  - injection Body as Signal Last. subst sig last replies.
    change (State t (localsInit []) = State m (localsInit [])) in Final.
    injection Final as Same. left. exact (conj Zero Same).
Qed.
End AguaLPendingBvarCalls.
Print Assumptions AguaLPendingBvarCalls.read_only AguaLPendingBvarCalls.memo
  AguaLPendingBvarCalls.trace.
