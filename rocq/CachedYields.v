(** Final-value reasoning for the actual state/error monad. Ignoring a
    guard does not assume it succeeds: failure has no returned value. *)
From ConLeche Require Import BlockInstall CachedState CachedDeclarationChecks CachedBlockOps.
Unset Implicit Arguments.
Module CachedYields.
Import BlockInstallation CachedState CachedDeclarationChecks.
Definition Yields {A}(m:CheckCM A)(P:A->Prop):=forall s a post,m s=ret(a,post)->P a.
Lemma pure A(a:A)P:P a->Yields(retC a)P.
Proof. intros Ha s b post H;inversion H;subst;exact Ha. Qed.
Lemma mono A(m:CheckCM A)P Q:Yields m P->(forall a,P a->Q a)->Yields m Q.
Proof. intros HM HQ s a post H;apply HQ;(eapply HM;exact H). Qed.
Lemma bind A B(m:CheckCM A)(f:A->CheckCM B)P:
 (forall a,Yields(f a)P)->Yields(bindC m f)P.
Proof. intros HF s b post H;apply bind_run in H as[a[mid[_ H]]];eapply HF;exact H. Qed.
Lemma bind_using A B(m:CheckCM A)(f:A->CheckCM B)P Q:
 Yields m P->(forall a,P a->Yields(f a)Q)->Yields(bindC m f)Q.
Proof. intros HM HF s b post H;apply bind_run in H as[a[mid[HA H]]];eapply HF;[eapply HM;exact HA|exact H]. Qed.
Lemma failure A kind site(P:A->Prop):Yields(lift(fail kind site))P.
Proof. intros s a post H;discriminate. Qed.
Lemma lift_success A(m:Result A)P:(forall a,m=ret a->P a)->Yields(lift m)P.
Proof. intros HM s a post H;apply lift_run in H as[H _];apply HM;exact H. Qed.
End CachedYields.
Print Assumptions CachedYields.bind_using.
