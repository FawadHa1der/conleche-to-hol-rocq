(** Actual full and infer-only cached application spine walks. The array
    stores arguments in encounter order; reverse-array substitution reads
    the innermost argument first. The two grades retain their different
    argument-checking behavior. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall CoreInference CachedState CachedCoreCalls
  CachedReverseBulk.
Import ListNotations.
Unset Implicit Arguments.
Module CachedInferenceSpine.
Import BlockInstallation CachedState CachedCoreCalls.
Definition defeqArgI r d a ta ty:=if CoreInference.isEagerReduce a then defeqE r d ta ty else defeq r d ta ty.
Definition checkArgI(full:bool)r d a ty:CheckCM unit:=if full then
  bindC(infer r d a)(fun ta=>bindC(defeqArgI r d a ta ty)(fun ok=>
    if ok then retC tt else fun _=>fail Invalid ParameterMismatch))else retC tt.
Fixpoint inferSpine full r d ty acc args:CheckCM Expr:=match args with
  |[]=>CachedReverseBulk.instListRevM ty acc 0
  |a::rest=>match ty with
    |EForall dom body=>
      bindC(CachedReverseBulk.instListRevM dom acc 0)(fun dom'=>
      bindC(checkArgI full r d a dom')(fun _=>inferSpine full r d body(acc++[a])rest))
    |_=>bindC(CachedReverseBulk.instListRevM ty acc 0)(fun ty'=>
      bindC(whnf r d ty')(fun w=>match w with
      |EForall dom body=>bindC(checkArgI full r d a dom)(fun _=>inferSpine full r d body[a]rest)
      |_=>fun _=>fail Invalid FormerTelescope end))end end.
Definition inferSpineI:=inferSpine true.
Definition inferSpineIOI:=inferSpine false.
Theorem nil_run:forall full r d ty acc s,inferSpine full r d ty acc[]s=
  ret(ListInstantiation.ListInstantiation.instantiateList ty(rev acc)0,s).
Proof. intros;apply CachedReverseBulk.reverse_effect. Qed.
Theorem pi_run:forall full r d dom body acc a rest s,
  inferSpine full r d(EForall dom body)acc(a::rest)s=
  bindC(checkArgI full r d a(ListInstantiation.ListInstantiation.instantiateList dom(rev acc)0))
    (fun _=>inferSpine full r d body(acc++[a])rest)s.
Proof. intros;cbn[inferSpine];unfold bindC at 1;rewrite CachedReverseBulk.reverse_effect;reflexivity. Qed.
Theorem other_run:forall full r d ty acc a rest,
  (forall dom body,ty<>EForall dom body) ->forall s,
  inferSpine full r d ty acc(a::rest)s=
  bindC(whnf r d(ListInstantiation.ListInstantiation.instantiateList ty(rev acc)0))
    (fun w=>match w with
      |EForall dom body=>bindC(checkArgI full r d a dom)(fun _=>inferSpine full r d body[a]rest)
      |_=>fun _=>fail Invalid FormerTelescope end)s.
Proof.
  intros full r d ty acc a rest h s;destruct ty;
    try(exfalso;apply(h ty1 ty2);reflexivity);
    cbn[inferSpine];unfold bindC at 1;rewrite CachedReverseBulk.reverse_effect;reflexivity.
Qed.
End CachedInferenceSpine.
Print Assumptions CachedInferenceSpine.pi_run.
Print Assumptions CachedInferenceSpine.other_run.
