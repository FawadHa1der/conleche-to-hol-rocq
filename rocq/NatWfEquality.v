(** The pinned equality model turns a checked WF characteristic statement
    into value equality, and makes a true guard hypothesis inhabitable. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics Kernel BasisSyntax
  OpenTyping NatWfTyping.
Import ListNotations.
Unset Implicit Arguments.
Module NatWfEquality.
Import OpenTyping NatWfTyping.
Section Equality.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name -> nat).
Hypothesis eq_pin : Env_find env eqName=Some BasisSyntax.eqRaw.
Theorem reading : forall g rho t a b,
  Sat (em_cval m) env phi g rho ->
  Infer env g (EConst t []) (ESort (LSucc LZero)) ->
  Infer env g a (EConst t []) -> Infer env g b (EConst t []) ->
  interp (em_cval m) env phi rho (eqExprAt t a b)=
  eqv (interp (em_cval m) env phi rho a) (interp (em_cval m) env phi rho b).
Proof.
  intros g rho t a b hs ht ha hb.
  pose proof (proj2 (proj2 (proj2 (@infer_sound V ST env m phi g _ _ ht rho hs)))) as hmT.
  pose proof (proj2 (proj2 (proj2 (@infer_sound V ST env m phi g _ _ ha rho hs)))) as hma.
  pose proof (proj2 (proj2 (proj2 (@infer_sound V ST env m phi g _ _ hb rho hs)))) as hmb.
  unfold eqExprAt; cbn [interp]; rewrite eq_pin.
  exact (@em_eq_law V ST env m BasisSyntax.eqRaw (LSucc LZero) phi
    (interp (em_cval m) env phi rho (EConst t []))
    (interp (em_cval m) env phi rho a) (interp (em_cval m) env phi rho b) eq_pin hmT hma hmb).
Qed.
Corollary eliminate : forall g rho t a b witness,
  Sat (em_cval m) env phi g rho ->
  Infer env g (EConst t []) (ESort (LSucc LZero)) ->
  Infer env g a (EConst t []) -> Infer env g b (EConst t []) ->
  witness ∈ˢ interp (em_cval m) env phi rho (eqExprAt t a b) ->
  interp (em_cval m) env phi rho a=interp (em_cval m) env phi rho b.
Proof. intros g rho t a b witness hs ht ha hb hw; rewrite (reading g rho t a b hs ht ha hb) in hw; exact (eq_of_mem_eqv hw). Qed.
Corollary introduce : forall g rho t a b,
  Sat (em_cval m) env phi g rho ->
  Infer env g (EConst t []) (ESort (LSucc LZero)) ->
  Infer env g a (EConst t []) -> Infer env g b (EConst t []) ->
  interp (em_cval m) env phi rho a=interp (em_cval m) env phi rho b ->
  pt ∈ˢ interp (em_cval m) env phi rho (eqExprAt t a b).
Proof. intros g rho t a b hs ht ha hb he; rewrite (reading g rho t a b hs ht ha hb),he; apply pt_mem_eqv_refl. Qed.
End Equality.
End NatWfEquality.
Print Assumptions NatWfEquality.eliminate.
