(** Monotone fuel families and finite witness composition for cached-core
    simulation. A shared fuel is constructed as the maximum of witnesses. *)
From Stdlib Require Import Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreKnot CachedEntry CachedInvariant
  ResultRefinement CoreFuelMonotonicity.
Unset Implicit Arguments.
Module FueledComputations.
Import BlockInstallation ResultRefinement.
Record Fueled(A:Type):=mkFueled{
  atFuel:nat->Result A;
  monotone:forall f g,f<=g ->Refines(atFuel f)(atFuel g)
}.
Arguments atFuel {A} _ _.
Arguments monotone {A} _ _ _ _ _ _.
Definition pure{A}(a:A):Fueled A.
Proof. refine(mkFueled A(fun _=>ret a)_);intros;apply reflexive. Defined.
Definition throw{A}(error:BlockError):Fueled A.
Proof. refine(mkFueled A(fun _=>inl error)_);intros;apply reflexive. Defined.
Definition bindF{A B}(p:Fueled A)(f:A->Fueled B):Fueled B.
Proof.
  refine(mkFueled B(fun fuel=>bind(atFuel p fuel)(fun x=>atFuel(f x)fuel))_).
  intros k l h;apply bind_refines;[apply monotone;exact h|intros;apply monotone;exact h].
Defined.
Definition Runs{A}(p:Fueled A)v:=exists fuel,atFuel p fuel=ret v.
Theorem runs_pure:forall A(a:A),Runs(pure a)a.
Proof. intros;exists 0;reflexivity. Qed.
Theorem runs_bind:forall A B(p:Fueled A)(f:A->Fueled B)v,
  Runs(bindF p f)v <->exists a,Runs p a /\Runs(f a)v.
Proof.
  intros A B p f v;split.
  - intros[k h];apply bind_ok in h as[a[hp hf]];exists a;split;exists k;assumption.
  - intros[a[[k hp][l hf]]];exists(Nat.max k l);cbn[bindF atFuel].
    rewrite(monotone p k(Nat.max k l)(Nat.le_max_l k l)a hp).
    exact(monotone(f a)l(Nat.max k l)(Nat.le_max_r k l)v hf).
Qed.
Theorem runs_increase:forall A(p:Fueled A)v fuel,atFuel p fuel=ret v ->forall larger,fuel<=larger ->atFuel p larger=ret v.
Proof. intros;exact(monotone p fuel larger H0 v H). Qed.
Definition unary(mode:CheckMode)(env:Env)(field:CachedEntry.Unary)(d:nat)(e:Expr):Fueled Expr.
Proof.
  refine(mkFueled Expr(fun fuel=>CachedInvariant.unaryCall field(CoreKnot.pureKnot mode fuel)env d e)_).
  intros f g h;pose proof(CoreFuelMonotonicity.all_slots f g h mode)as hs.
  destruct field;cbn[CachedInvariant.unaryCall];eauto with refinement.
Defined.
Definition equality(mode:CheckMode)(env:Env)(d:nat)(a b:Expr):Fueled bool.
Proof.
  refine(mkFueled bool(fun fuel=>CoreReduction.defeq(CoreKnot.pureKnot mode fuel)env d a b)_).
  intros f g h;exact(equal_refines _ _(CoreFuelMonotonicity.all_slots f g h mode)env d a b).
Defined.
Definition eagerEquality(mode:CheckMode)(env:Env)(d:nat)(a b:Expr):Fueled bool.
Proof.
  refine(mkFueled bool(fun fuel=>CoreReduction.defeqE(CoreKnot.pureKnot mode fuel)env d a b)_).
  intros f g h;exact(eager_refines _ _(CoreFuelMonotonicity.all_slots f g h mode)env d a b).
Defined.
End FueledComputations.
Print Assumptions FueledComputations.runs_bind.
Print Assumptions FueledComputations.unary.
