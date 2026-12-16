(** The immediate definition and opaque paths both call env_push. The
    subsequent native gates may fail, but on success they leave the
    returned view in the original local. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaCheckerSourceProgram
  AguaCheckerSourcePart006 AguaCheckerSourcePart007 AguaLPendingEnvPush.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaPromotionList.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingImmediatePush.

Lemma defn_code : lookup AguaCheckerSourceProgram "check_defn_val" = Some AguaCheckerSourceFn0216.
Proof. reflexivity. Qed.
Lemma opaque_code : lookup AguaCheckerSourceProgram "check_opaque_val" = Some AguaCheckerSourceFn0224.
Proof. reflexivity. Qed.
Lemma decl_defn_code : lookup AguaCheckerSourceProgram "check_decl_defn" = Some AguaCheckerSourceFn0212.
Proof. reflexivity. Qed.
Lemma decl_opaque_code : lookup AguaCheckerSourceProgram "check_decl_opaque" = Some AguaCheckerSourceFn0213.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run W U add X64Words.eqb ld64.

Local Ltac reduce_call H :=
  cbn [bind step evalC evalCmp evalE evalArgs evalBin heap locals localsInit nth
       setLocs setLoc Nat.eqb hd tl] in H.

Lemma defn_value fuel v ptr s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "check_defn_val" [v;ptr] s = Ok (values,t) ->
  U (hd (W 0) values) = U v + 1.
Proof.
  intro Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ defn_code Call)
    as (signal & last & H & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in H; discriminate|].
  rewrite exec_unroll in H.
  cbn [AguaCheckerSourceFn0216 body] in H. reduce_call H.
  destruct (ld64 (heap s) (tier0 136) (add ptr (W 5))) as [bodyWord|err]; reduce_call H; [|discriminate].
  destruct (ld64 (heap s) (tier0 136) (add ptr (W 4))) as [ty|err]; reduce_call H; [|discriminate].
  rewrite invoke_from_run in H. cbn [heap setLoc] in H.
  destruct (run AguaCheckerSourceProgram k "install_value_guards" [v;add ptr (W 1);bodyWord] (heap s))
    as [[guarded m1]|err] eqn:Guards; reduce_call H; [|discriminate].
  rewrite invoke_from_run in H. cbn [heap setLoc] in H.
  destruct (run AguaCheckerSourceProgram k "infer_type_core" [v;W 0;bodyWord] m1)
    as [[inferred m2]|err] eqn:Infer; reduce_call H; [|discriminate].
  rewrite invoke_from_run in H. cbn [heap setLoc] in H.
  destruct (run AguaCheckerSourceProgram k "is_def_eq_core" [v;W 0;hd (W 0) inferred;ty] m2)
    as [[compared m3]|err] eqn:Compared; reduce_call H; [|discriminate].
  destruct (X64Words.eqb (hd (W 0) compared) (W 0)); reduce_call H; [discriminate|].
  rewrite invoke_from_run in H. cbn [heap setLoc] in H.
  destruct (run AguaCheckerSourceProgram k "env_push" [v;ptr] m3)
    as [[pushed m4]|err] eqn:Push; reduce_call H; [|discriminate].
  injection H as Emit Done. subst signal. rewrite Result.
  exact (proj2 (AguaLPendingEnvPush.push _ _ _ _ _ _
    (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Push))).
Qed.

Lemma opaque_value fuel v ptr s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "check_opaque_val" [v;ptr] s = Ok (values,t) ->
  U (hd (W 0) values) = U v + 1.
Proof.
  intro Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ opaque_code Call)
    as (signal & last & H & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in H; discriminate|].
  rewrite exec_unroll in H.
  cbn [AguaCheckerSourceFn0224 body] in H. reduce_call H.
  destruct (ld64 (heap s) (tier0 136) (add ptr (W 5))) as [bodyWord|err]; reduce_call H; [|discriminate].
  destruct (ld64 (heap s) (tier0 136) (add ptr (W 4))) as [ty|err]; reduce_call H; [|discriminate].
  rewrite invoke_from_run in H. cbn [heap setLoc] in H.
  destruct (run AguaCheckerSourceProgram k "install_value_guards" [v;add ptr (W 1);bodyWord] (heap s))
    as [[guarded m1]|err] eqn:Guards; reduce_call H; [|discriminate].
  rewrite invoke_from_run in H. cbn [heap setLoc] in H.
  destruct (run AguaCheckerSourceProgram k "infer_type_core" [v;W 0;bodyWord] m1)
    as [[inferred m2]|err] eqn:Infer; reduce_call H; [|discriminate].
  rewrite invoke_from_run in H. cbn [heap setLoc] in H.
  destruct (run AguaCheckerSourceProgram k "is_def_eq_core" [v;W 0;hd (W 0) inferred;ty] m2)
    as [[compared m3]|err] eqn:Compared; reduce_call H; [|discriminate].
  destruct (X64Words.eqb (hd (W 0) compared) (W 0)); reduce_call H; [discriminate|].
  rewrite invoke_from_run in H. cbn [heap setLoc] in H.
  destruct (run AguaCheckerSourceProgram k "env_push" [v;ptr] m3)
    as [[pushed m4]|err] eqn:Push; reduce_call H; [|discriminate].
  injection H as Emit Done. subst signal. rewrite Result.
  exact (proj2 (AguaLPendingEnvPush.push _ _ _ _ _ _
    (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Push))).
Qed.

Theorem definition fuel i v s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "check_decl_defn" [i;v] s = Ok (values,t) ->
  U (hd (W 0) values) = U v + 1.
Proof.
  intro Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ decl_defn_code Call)
    as (signal & last & H & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in H; discriminate|].
  rewrite exec_unroll in H.
  cbn [AguaCheckerSourceFn0212 body] in H. reduce_call H.
  rewrite invoke_from_run in H. cbn [heap] in H.
  destruct (run AguaCheckerSourceProgram k "erec_ci" [i;W 1] (heap s))
    as [[ci m1]|err] eqn:Ci; reduce_call H; [|discriminate].
  destruct (ld64 m1 (tier0 136) (add (hd (W 0) ci) (W 1))) as [name|err]; reduce_call H; [|discriminate].
  rewrite invoke_from_run in H. cbn [heap setLoc] in H.
  destruct (run AguaCheckerSourceProgram k "check_constant_val" [v;add (hd (W 0) ci) (W 1)] m1)
    as [[checked m2]|err] eqn:Constant; reduce_call H; [|discriminate].
  rewrite invoke_from_run in H. cbn [heap setLoc] in H.
  destruct (run AguaCheckerSourceProgram k "check_defn_val" [v;hd (W 0) ci] m2)
    as [[result m3]|err] eqn:Value; reduce_call H; [|discriminate].
  rewrite invoke_from_run in H. cbn [heap setLoc] in H.
  destruct (run AguaCheckerSourceProgram k "defn_nat_gate" [v;hd (W 0) result;name] m3)
    as [[natChecked m4]|err] eqn:NatGate; reduce_call H; [|discriminate].
  rewrite invoke_from_run in H. cbn [heap setLoc] in H.
  destruct (run AguaCheckerSourceProgram k "defn_div_gate" [v;hd (W 0) result;name] m4)
    as [[divChecked m5]|err] eqn:DivGate; reduce_call H; [|discriminate].
  injection H as Emit Done. subst signal. rewrite Result.
  exact (defn_value _ _ _ _ _ _ (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Value)).
Qed.

Theorem opaque_body fuel i v s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "check_decl_opaque" [i;v] s = Ok (values,t) ->
  U (hd (W 0) values) = U v + 1.
Proof.
  intro Call.
  destruct (@invoke_body _ _ _ _ _ _ _ _ decl_opaque_code Call)
    as (signal & last & H & Result & _).
  destruct fuel as [|k]; [rewrite exec_zero in H; discriminate|].
  rewrite exec_unroll in H.
  cbn [AguaCheckerSourceFn0213 body] in H. reduce_call H.
  rewrite invoke_from_run in H. cbn [heap] in H.
  destruct (run AguaCheckerSourceProgram k "erec_ci" [i;W 0] (heap s))
    as [[ci m1]|err] eqn:Ci; reduce_call H; [|discriminate].
  destruct (ld64 m1 (tier0 136) (add (hd (W 0) ci) (W 1))) as [name|err]; reduce_call H; [|discriminate].
  destruct (ld64 m1 (tier0 136) (add (hd (W 0) ci) (W 5))) as [bodyWord|err]; reduce_call H; [|discriminate].
  rewrite invoke_from_run in H. cbn [heap setLoc] in H.
  destruct (run AguaCheckerSourceProgram k "check_constant_val" [v;add (hd (W 0) ci) (W 1)] m1)
    as [[checked m2]|err] eqn:Constant; reduce_call H; [|discriminate].
  rewrite invoke_from_run in H. cbn [heap setLoc] in H.
  destruct (run AguaCheckerSourceProgram k "check_opaque_val" [v;hd (W 0) ci] m2)
    as [[result m3]|err] eqn:Value; reduce_call H; [|discriminate].
  rewrite invoke_from_run in H. cbn [heap setLoc] in H.
  destruct (run AguaCheckerSourceProgram k "pin_at" [W 43] m3)
    as [[pinA m4]|err] eqn:PinA; reduce_call H; [|discriminate].
  rewrite invoke_from_run in H. cbn [heap setLoc] in H.
  destruct (run AguaCheckerSourceProgram k "pin_at" [W 44] m4)
    as [[pinB m5]|err] eqn:PinB; reduce_call H; [|discriminate].
  repeat match type of H with
  | context [if X64Words.eqb ?x ?y then _ else _] =>
      destruct (X64Words.eqb x y); reduce_call H
  end.
  all: try (rewrite invoke_from_run in H; cbn [heap setLoc] in H;
    destruct (run AguaCheckerSourceProgram k "check_reduce_pin" [v;hd (W 0) result;name;bodyWord] m5)
      as [[reduced m6]|err] eqn:Reduce; reduce_call H; [|discriminate]).
  all: injection H as Emit Done; subst signal; rewrite Result;
    exact (opaque_value _ _ _ _ _ _ (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Value)).
Qed.

End AguaLPendingImmediatePush.
Print Assumptions AguaLPendingImmediatePush.definition AguaLPendingImmediatePush.opaque_body.
