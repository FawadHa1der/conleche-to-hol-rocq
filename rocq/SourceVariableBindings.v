(** Canonical contexts for the actual source free-variable lists.
    Bindings use exact source annotations. Replacement maps are checked
    syntactically, so temporary member holes do not rely on the legacy
    point interpretation of free variables. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity OpenTyping FlatTeleAcc FieldInvariants
  MajorPreparation SourceFrame SourceBindingContext.
Import ListNotations.
Unset Implicit Arguments.
Module SourceVariableBindings.
Import BlockInstallation BlockPositivity OpenTyping MajorPreparation SourceFrame.
Definition Known vars e:=forall i ty,In(i,ty)(fvarLeaves e)->nth_error vars i=Some(EFVar i ty).
Definition ContextOf vars:=rev(FlatTelescopeAccessibility.readFields 0(map fvarTypeD vars)).
Lemma known_sub:forall vars e e',LeavesSub e' e->Known vars e->Known vars e'.
Proof. intros vars e e' hs hk i ty hi;exact(hk i ty(hs(i,ty)hi)). Qed.
Lemma known_app:forall vars a b,Known vars(EApp a b)<->Known vars a /\Known vars b.
Proof.
  intros vars a b;unfold Known;cbn[fvarLeaves];split;[intro h;split;intros i ty hi;apply h;apply in_app_iff;auto|].
  intros[ha hb]i ty hi;apply in_app_iff in hi as[hi|hi];auto.
Qed.
Lemma known_fvar:forall vars i ty,nth_error vars i=Some(EFVar i ty)->Known vars ty->Known vars(EFVar i ty).
Proof. intros vars i ty hh hk j t[he|hi];[inversion he;subst;exact hh|exact(hk j t hi)]. Qed.
Lemma known_append:forall vars extra e,Known vars e->Known(vars++extra)e.
Proof.
  intros vars extra e hk i ty hi;pose proof(hk i ty hi)as he;rewrite nth_error_app1;[exact he|apply nth_error_Some;rewrite he;discriminate].
Qed.
Lemma known_instantiate:forall vars e v k,Known vars e->Known vars v->Known vars(instantiate1 e v k).
Proof. intros vars e v k he hv i ty hi;destruct(instantiate_leaves e v k(i,ty)hi);auto. Qed.
Lemma known_images:forall e src vars f,
  (forall i,i<src->exists image,f i=Some image /\Known vars image)->
  fvarRange e<=src->Known vars(replaceFVars f e).
Proof.
  induction e;intros src vars f images hb;cbn[replaceFVars].
  - intros i ty hi;contradiction.
  - destruct(images n ltac:(cbn[fvarRange]in hb;lia))as[image[he hk]];rewrite he;exact hk.
  - intros i ty hi;contradiction.
  - intros i ty hi;contradiction.
  - apply known_app;split;[apply(IHe1 src vars f images)|apply(IHe2 src vars f images)];cbn[fvarRange]in hb;lia.
  - change(Known vars(EApp(replaceFVars f e1)(replaceFVars f e2)));apply known_app;split;
      [apply(IHe1 src vars f images)|apply(IHe2 src vars f images)];cbn[fvarRange]in hb;lia.
  - change(Known vars(EApp(replaceFVars f e1)(replaceFVars f e2)));apply known_app;split;
      [apply(IHe1 src vars f images)|apply(IHe2 src vars f images)];cbn[fvarRange]in hb;lia.
  - change(Known vars(EApp(replaceFVars f e1)(EApp(replaceFVars f e2)(replaceFVars f e3))));apply known_app;split.
    + apply(IHe1 src vars f images);cbn[fvarRange]in hb;lia.
    + apply known_app;split;[apply(IHe2 src vars f images)|apply(IHe3 src vars f images)];cbn[fvarRange]in hb;lia.
  - intros i ty hi;contradiction.
  - exact(IHe src vars f images hb).
Qed.
Lemma known_scoped:forall e vars,
  (forall i ty,nth_error vars i=Some(EFVar i ty)->WScoped i ty)->Known vars e->WScoped(length vars)e.
Proof.
  induction e;intros vars good hk;cbn[WScoped wscopedB];try reflexivity.
  - pose proof(hk n e(or_introl eq_refl))as hn;apply andb_true_iff;split.
    + apply Nat.ltb_lt;apply nth_error_Some;rewrite hn;discriminate.
    + exact(good n e hn).
  - apply known_app in hk as[ha hb];apply andb_true_iff;split;[exact(IHe1 vars good ha)|exact(IHe2 vars good hb)].
  - change(Known vars(EApp e1 e2))in hk;apply known_app in hk as[ha hb];apply andb_true_iff;split;[exact(IHe1 vars good ha)|exact(IHe2 vars good hb)].
  - change(Known vars(EApp e1 e2))in hk;apply known_app in hk as[ha hb];apply andb_true_iff;split;[exact(IHe1 vars good ha)|exact(IHe2 vars good hb)].
  - change(Known vars(EApp e1(EApp e2 e3)))in hk;apply known_app in hk as[ha hb];apply known_app in hb as[hb hc].
    apply andb_true_iff;split;[apply andb_true_iff;split;[exact(IHe1 vars good ha)|exact(IHe2 vars good hb)]|exact(IHe3 vars good hc)].
  - exact(IHe vars good hk).
Qed.
Theorem known_frame:forall vars e,
  (forall i ty,nth_error vars i=Some(EFVar i ty)->Frame i ty)->Known vars e->bvarBound e=0->Frame(length vars)e.
Proof.
  intros vars e good hk hb;split;[apply known_scoped;[intros;exact(proj1(good _ _ H))|exact hk]|split;[exact hb|]].
  intros[i ty]hi;exact(proj1(proj2(good i ty(hk i ty hi)))).
Qed.
Theorem exact_bindings:forall vars e,Known vars e->SourceBindingContext.ExactBindings(length vars)(ContextOf vars)e.
Proof.
  intros vars e hk i ty hi;pose proof(hk i ty hi)as he.
  assert(hb:i<length vars)by(apply nth_error_Some;rewrite he;discriminate).
  unfold ContextOf;rewrite nth_error_rev,ConstructorFieldInvariants.readFields_length,length_map.
  assert(hl:(length vars-1-i <? length vars)=true)by(apply Nat.ltb_lt;lia);rewrite hl.
  replace(length vars-S(length vars-1-i))with i by lia.
  assert(hnth:nth_error(map fvarTypeD vars)i=Some ty)by(rewrite nth_error_map,he;reflexivity).
  exact(ConstructorFieldInvariants.readFields_nth _ 0 i ty hnth).
Qed.
Lemma context_length:forall vars,length(ContextOf vars)=length vars.
Proof. intros;unfold ContextOf;rewrite length_rev,ConstructorFieldInvariants.readFields_length,length_map;reflexivity. Qed.
End SourceVariableBindings.
Print Assumptions SourceVariableBindings.known_images.
Print Assumptions SourceVariableBindings.exact_bindings.
