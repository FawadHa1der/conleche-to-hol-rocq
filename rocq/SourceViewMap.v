(** Finite materialization of a lookup function on its actual support.
    Repeated support keys are harmless: each reads the same function. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax SourceIndex.
Import ListNotations.
Unset Implicit Arguments.
Module SourceViewMap.
Fixpoint gather{A}(f:Name->option A)(ns:list Name):list(Name*A):=match ns with
 |[]=>[]|n::rest=>match f n with None=>gather f rest|Some x=>(n,x)::gather f rest end end.
Fixpoint lookup{A}(m:list(Name*A))n:option A:=match m with
 |[]=>None|(k,x)::rest=>if Name_eqb k n then Some x else lookup rest n end.
Lemma missing A(f:Name->option A)ns n:f n=None->lookup(gather f ns)n=None.
Proof.
 intro Absent;induction ns as[|k ns IH];[reflexivity|].
 cbn[gather];destruct(f k)as[x|]eqn:Key;[|exact IH];cbn[lookup].
 destruct(Name_eqb k n)eqn:Same;[apply Name_eqb_eq in Same;subst k;congruence|exact IH].
Qed.
Lemma present A(f:Name->option A)ns n:In n ns->lookup(gather f ns)n=f n.
Proof.
 induction ns as[|k ns IH];intro Member;[contradiction|].
 cbn[gather];destruct(f k)as[x|]eqn:Key.
 - cbn[lookup];destruct(Name_eqb k n)eqn:Same.
   + apply Name_eqb_eq in Same;subst k;congruence.
   + apply IH;destruct Member as[Same'|Tail];[subst k;rewrite Name_eqb_refl in Same;discriminate|exact Tail].
 - destruct Member as[Same|Tail];[subst k;symmetry;rewrite Key;symmetry;apply missing;exact Key|apply IH;exact Tail].
Qed.
Theorem complete A(f:Name->option A)ns:
 (forall n x,f n=Some x->In n ns)->forall n,lookup(gather f ns)n=f n.
Proof.
 intros Support n;destruct(f n)as[x|]eqn:Found.
 - rewrite(present A f ns n(Support n x Found));exact Found.
 - apply missing;exact Found.
Qed.
Theorem index_lookup ns(f:Name->option(nat*ConstantInfo))n:
 SourceIndex.getIndex(gather f ns)n=lookup(gather f ns)n.
Proof. generalize(gather f ns);intro xs;induction xs as[|[k x]xs IH];cbn[SourceIndex.getIndex lookup];[reflexivity|rewrite IH;reflexivity]. Qed.
Lemma member A(f:Name->option A)ns n x:In(n,x)(gather f ns)->f n=Some x.
Proof.
 induction ns as[|k ns IH];intro Member;[contradiction|].
 cbn[gather]in Member;destruct(f k)as[y|]eqn:Key.
 - destruct Member as[Same|Tail];[injection Same;intros;subst;exact Key|apply IH;exact Tail].
 - apply IH;exact Member.
Qed.
Theorem table_lookup ns(f:Name->option ProjTable):
 (forall n t,f n=Some t->pt_structName t=n)->forall n,
 find_table(map snd(gather f ns))n=lookup(gather f ns)n.
Proof.
 intro Named;intro n;induction ns as[|k ns IH];[reflexivity|].
 cbn[gather];destruct(f k)as[t|]eqn:Key;[|exact IH].
 cbn[map snd find_table lookup];rewrite(Named k t Key),IH;reflexivity.
Qed.
End SourceViewMap.
Print Assumptions SourceViewMap.complete.
Print Assumptions SourceViewMap.table_lookup.
