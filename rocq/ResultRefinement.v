(** Success refinement for the actual pure source computations. This is the
    relation needed to combine different cache-backed fuel witnesses. Errors
    need not agree when the larger computation has more fuel. *)
From ConLeche Require Import Syntax BlockInstall CoreReduction.
Unset Implicit Arguments.
Module ResultRefinement.
Import BlockInstallation.
Definition Refines{A}(p q:Result A):Prop:=forall v,p=ret v ->q=ret v.
Lemma reflexive:forall A(p:Result A),Refines p p.
Proof. intros A p v h;exact h. Qed.
Lemma transitive:forall A(p q r:Result A),Refines p q ->Refines q r ->Refines p r.
Proof. intros A p q r hp hq v h;apply hq;apply hp;exact h. Qed.
Lemma bind_refines:forall A B(p q:Result A)(f g:A->Result B),
  Refines p q ->(forall a,Refines(f a)(g a)) ->Refines(bind p f)(bind q g).
Proof.
  intros A B p q f g hp hf v h;apply bind_ok in h as[a[ha hv]];rewrite(hp a ha);exact(hf a v hv).
Qed.
Lemma failure:forall A kind site(p:Result A),Refines(fail kind site)p.
Proof. intros A kind site p v h;discriminate. Qed.
Record OpsRefines(p q:CheckerOps):Prop:=mkOpsRefines{
  infer_refines:forall env d e,Refines(opInfer p env d e)(opInfer q env d e);
  defeq_refines:forall env d a b,Refines(opDefEq p env d a b)(opDefEq q env d a b);
  sort_refines:forall env d e,Refines(opEnsureSort p env d e)(opEnsureSort q env d e);
  whnf_refines:forall env d e,Refines(opWhnf p env d e)(opWhnf q env d e)
}.
Record CallsRefine(p q:CoreReduction.Calls):Prop:=mkCallsRefine{
  core_refines:forall cheap env d e,Refines(CoreReduction.whnfCore p cheap env d e)(CoreReduction.whnfCore q cheap env d e);
  normal_refines:forall env d e,Refines(CoreReduction.whnf p env d e)(CoreReduction.whnf q env d e);
  full_refines:forall env d e,Refines(CoreReduction.infer p env d e)(CoreReduction.infer q env d e);
  equal_refines:forall env d a b,Refines(CoreReduction.defeq p env d a b)(CoreReduction.defeq q env d a b);
  eager_refines:forall env d a b,Refines(CoreReduction.defeqE p env d a b)(CoreReduction.defeqE q env d a b);
  io_refines:forall env d e,Refines(CoreReduction.inferIO p env d e)(CoreReduction.inferIO q env d e)
}.
Create HintDb refinement.
#[export] Hint Resolve reflexive infer_refines defeq_refines sort_refines whnf_refines
  core_refines normal_refines full_refines equal_refines eager_refines io_refines:refinement.
Ltac steps:=repeat first[
  solve[eauto with refinement]|
  apply bind_refines;[|intro]|
  match goal with
  | |- Refines (match ?x with _=>_ end) (match ?x with _=>_ end)=>destruct x
  end].
Theorem ensureSort_refines:forall p q,CallsRefine p q ->forall env d e,
  Refines(CoreReduction.ensureSort p env d e)(CoreReduction.ensureSort q env d e).
Proof. intros;unfold CoreReduction.ensureSort;steps. Qed.
Theorem checker_refines:forall p q,CallsRefine p q ->OpsRefines(CoreReduction.checkerOps p)(CoreReduction.checkerOps q).
Proof.
  intros p q h;constructor;cbn[CoreReduction.checkerOps opInfer opDefEq opEnsureSort opWhnf];
    eauto using ensureSort_refines with refinement.
Qed.
Theorem io_view_refines:forall p q,CallsRefine p q ->CallsRefine(CoreReduction.ioView p)(CoreReduction.ioView q).
Proof. intros p q h;constructor;cbn[CoreReduction.ioView CoreReduction.whnfCore CoreReduction.whnf CoreReduction.infer CoreReduction.defeq CoreReduction.defeqE CoreReduction.inferIO];eauto with refinement. Qed.
End ResultRefinement.
Print Assumptions ResultRefinement.checker_refines.
