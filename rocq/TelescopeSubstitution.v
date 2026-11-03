(** Telescope fits commute with ordinary term and universe substitution.
    The raw arity premise prevents a substituted variable from manufacturing
    additional telescope binders. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Denotes Semantics SpineModel.
Import ListNotations.
Unset Implicit Arguments.
Module TelescopeSubstitution.
Lemma arity_inst : forall n T a k, SpineModel.teleArity n T=true -> SpineModel.teleArity n (inst T a k)=true.
Proof.
  induction n as [|n ih]; intros T a k h; [reflexivity|].
  destruct T; try discriminate; cbn [inst SpineModel.teleArity]; apply ih; exact h.
Qed.
Section Fits.
Context {V : Type} `{ST : SetTheory V}.
Variable (cv : Name->(Name->nat)->V) (env : Env) (phi : Name->nat).
Lemma fit_ext : forall xs T rho rho' rest,
  (forall i, rho i=rho' i) ->
  SpineModel.TeleFit cv env phi rho T xs rest -> SpineModel.TeleFit cv env phi rho' T xs rest.
Proof.
  induction xs as [|x xs ih]; intros T rho rho' rest he hf.
  - apply SpineModel.fit_nil_inv in hf; subst rest; rewrite (interp_ext cv env phi T he); constructor.
  - inversion hf; subst; constructor.
    + rewrite <-(interp_ext cv env phi A he); assumption.
    + eapply ih; [|eassumption]; intros [|i]; [reflexivity|apply he].
Qed.
Lemma pushed_inst : forall a k rho x i,
  instE (interp cv env phi (shiftE (S k) 0 (push x rho)) a) (S k) (push x rho) i=
  push x (instE (interp cv env phi (shiftE k 0 rho) a) k rho) i.
Proof.
  intros a k rho x i; rewrite (interp_ext cv env phi a (shiftE_succ_push k x rho)); symmetry; apply push_instE.
Qed.
Theorem fit_inst : forall xs T a k rho rest,
  SpineModel.teleArity (length xs) T=true ->
  SpineModel.TeleFit cv env phi rho (inst T a k) xs rest <->
  SpineModel.TeleFit cv env phi (instE (interp cv env phi (shiftE k 0 rho) a) k rho) T xs rest.
Proof.
  induction xs as [|x xs ih]; intros T a k rho rest harity.
  - split; intro hf; apply SpineModel.fit_nil_inv in hf; subst rest.
    + rewrite interp_inst; constructor.
    + rewrite <-interp_inst; constructor.
  - destruct T as [i|i ty|u|c us|f b|A B|A B|A v B|lit|sn i e]; try discriminate.
    cbn [SpineModel.teleArity length] in harity; cbn [inst]; split; intro hf; inversion hf; subst; clear hf.
    + constructor.
      * rewrite <-interp_inst; assumption.
      * apply (fit_ext xs B _ _ rest (pushed_inst a k rho x)).
        apply (proj1 (ih B a (S k) (push x rho) rest harity)); assumption.
    + constructor.
      * rewrite interp_inst; assumption.
      * apply (proj2 (ih B a (S k) (push x rho) rest harity)).
        apply (fit_ext xs B _ _ rest (fun i=>eq_sym (pushed_inst a k rho x i))); assumption.
Qed.
Corollary fit_inst0 : forall xs T a rho rest,
  SpineModel.teleArity (length xs) T=true ->
  SpineModel.TeleFit cv env phi rho (inst0 T a) xs rest <->
  SpineModel.TeleFit cv env phi (push (interp cv env phi rho a) rho) T xs rest.
Proof.
  intros xs T a rho rest ha; unfold inst0; rewrite (fit_inst xs T a 0 rho rest ha).
  split; intro h; eapply fit_ext; [|exact h| |exact h]; intro i;
    rewrite (interp_ext cv env phi a (shiftE_zero rho)); [apply instE_zero|symmetry; apply instE_zero].
Qed.
End Fits.
Section Levels.
Context {V : Type} `{ST : SetTheory V}.
Variable (cv : Name->(Name->nat)->V) (env : Env).
Hypothesis congruent : forall n phi psi, (forall p, phi p=psi p) -> cv n phi=cv n psi.
Theorem fit_levels : forall xs T ps us phi rho rest,
  SpineModel.TeleFit cv env phi rho (instL ps us T) xs rest <->
  SpineModel.TeleFit cv env (Level_substFn phi ps us) rho T xs rest.
Proof.
  induction xs as [|x xs ih]; intros T ps us phi rho rest.
  - split; intro hf; apply SpineModel.fit_nil_inv in hf; subst rest.
    + rewrite (interp_instL cv congruent); constructor.
    + rewrite <-(interp_instL cv congruent); constructor.
  - destruct T; cbn [instL]; split; intro hf; inversion hf; subst; clear hf; constructor.
    + rewrite <-(interp_instL cv congruent); assumption.
    + apply (proj1 (ih _ ps us phi _ rest)); assumption.
    + rewrite (interp_instL cv congruent); assumption.
    + apply (proj2 (ih _ ps us phi _ rest)); assumption.
Qed.
End Levels.
End TelescopeSubstitution.
Print Assumptions TelescopeSubstitution.fit_inst0.
Print Assumptions TelescopeSubstitution.fit_levels.
