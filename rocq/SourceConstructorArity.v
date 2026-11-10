(** Constructor parameter arities follow from the actual checked source
    telescopes, including every member of a mutual block. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall FormerCheckFacts ConstructorGroupFacts.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructorArity.
Import BlockInstallation.
Module B:=InductiveBlocks.
Definition Has(np:nat)(ca:ConstantVal*nat):=length(FormerCheckFacts.parameters np(fst ca))=np.
Theorem sum:forall ops env0 env c lps np ni sort prop large former cs out sorts,
  checkSumCtors ops env0 env c lps np ni sort prop large former cs=ret(out,sorts)->Forall(Has np)out.
Proof.
  intros ops env0 env c lps np ni sort prop large former cs out sorts hr.
  destruct(ConstructorGroupFacts.checkSumCtors_items _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr)as[-> items].
  apply Forall_forall;intros[cv nf]hin;apply In_nth_error in hin as[j hj].
  destruct(items j cv nf hj)as[us[hu hc]].
  exact(proj1(B.stripPis_rebuild _ _ _ _(ConstructorGroupFacts.checkSumCtor_parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc))).
Qed.
Theorem block:forall ops env0 env p members css sorts,
  checkBlockCtors ops env0 env p members=ret(css,sorts)->Forall(Forall(Has(B.bs_nP p)))css.
Proof.
  intros ops env0 env p members;induction members as[|[ms cv]rest ih];intros css sorts hr.
  - inversion hr;constructor.
  - cbn[checkBlockCtors]in hr;apply bind_ok in hr as[[cs us][hc hr]];
      apply bind_ok in hr as[[more rows][ht hr]];inversion hr;subst css sorts.
    constructor;[eapply sum;exact hc|exact(ih more rows ht)].
Qed.
End SourceConstructorArity.
Print Assumptions SourceConstructorArity.block.
