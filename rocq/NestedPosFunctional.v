(** A positivity judgment's normal forms are determined by its input,
    even when two derivations record different visited-container forests.
    This identifies the actual recorded constructor normal form with the
    one used by its semantic derivation. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity NestedPosDeriv.
Import ListNotations.
Unset Implicit Arguments.
Module NestedPosFunctional.
Import BlockInstallation BlockPositivity NestedPositivity.
Section Functional.
Variables(ops:CheckerOps)(env:Env)(ctx:NestCtx).
Definition Fun(j:PosJ):Prop:=match j with
  |field prog dep kb e kind nf=>forall kind' nf' trees,
    PosD ops env ctx(field prog dep kb e kind' nf')trees->kind=kind' /\nf=nf'
  |tele prog base nf j cur ks nds res=>forall ks' nds' res' trees,
    PosD ops env ctx(tele prog base nf j cur ks' nds' res')trees->ks=ks' /\nds=nds' /\res=res'
  |_=>True end.
Ltac normalize_runs:=
  repeat match goal with
  |h1:opWhnf ?ops ?env ?d ?e=ret ?w,h2:opWhnf ?ops ?env ?d ?e=ret ?w'|-_=>
    rewrite h1 in h2;inversion h2;clear h2;subst
  |h1:getAppFn ?w=EFVar ?i ?ty,h2:getAppFn ?w=EFVar ?j ?ty'|-_=>
    rewrite h1 in h2;inversion h2;clear h2;subst
  end;cbn[getAppFn]in *.
Theorem functional:forall j trees,PosD ops env ctx j trees->Fun j.
Proof.
  intros j trees deriv;induction deriv;cbn[Fun]in *;try exact I;
    intros;match goal with h:PosD _ _ _ _ _|-_=>inversion h;subst;clear h end;
    normalize_runs;try congruence;try solve[exfalso;lia];try solve[repeat split;reflexivity].
  all: repeat match goal with
    |ih:forall kind nf trees,PosD _ _ _(field ?prog ?dep ?kb ?e kind nf)trees->_,
     h:PosD _ _ _(field ?prog ?dep ?kb ?e ?kind ?nf)?trees|-_=>
      destruct(ih kind nf trees h)as[he hn];clear ih;subst
    |ih:forall ks nds res trees,PosD _ _ _(tele ?prog ?base ?nf ?j ?cur ks nds res)trees->_,
     h:PosD _ _ _(tele ?prog ?base ?nf ?j ?cur ?ks ?nds ?res)?trees|-_=>
      destruct(ih ks nds res trees h)as[hk[hn hr]];clear ih;subst
    end;repeat split;reflexivity.
Qed.
Theorem telescope:forall prog base nf j cur ks nds res ts ks' nds' res' ts',
  PosD ops env ctx(tele prog base nf j cur ks nds res)ts->
  PosD ops env ctx(tele prog base nf j cur ks' nds' res')ts'->
  ks=ks' /\nds=nds' /\res=res'.
Proof. intros;exact(functional _ _ H _ _ _ _ H0). Qed.
End Functional.
End NestedPosFunctional.
Print Assumptions NestedPosFunctional.functional.
