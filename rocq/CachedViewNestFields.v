(** Exact nested-field and constructor normalization under pointwise
    recursive calls, context reads and shared block operations. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockPositivity SourceIndex SourceNestContextTwin
 CachedBlockOps CachedBlockPositivity CachedPointwise CachedViewBlockOps.
Unset Implicit Arguments.
Module CachedViewNestFields.
Import BlockPositivity CachedBlockPositivity CachedPointwise.
Definition Walks(x y:CachedBlockPositivity.Walk):=forall prog d k e st,Same(x prog d k e st)(y prog d k e st).
Theorem fields x y:Walks x y->forall n prog base j cur st,
 Same(nestFields x prog base n j cur st)(nestFields y prog base n j cur st).
Proof.
 intros Calls n;induction n;intros;[apply reflexive|].
 destruct cur;cbn[nestFields];try apply reflexive.
 apply bind_same;[apply Calls|intro];apply bind_same;[apply IHn|intro;apply reflexive].
Qed.
Theorem ctors p q a b ctxA ctxB x y:
 CachedViewBlockOps.Equal p q->SourceNestContextTwin.Equal ctxA ctxB->
 (forall crest,Walks(x crest)(y crest))->forall cs prog hi us ds names holes st,
 Same(nestCtors ctxA p a x prog hi us ds names holes cs st)
 (nestCtors ctxB q b y prog hi us ds names holes cs st).
Proof.
 intros Ops Ctx Calls cs;induction cs as[|[cv nf]cs IH];intros;[apply reflexive|].
 cbn[nestCtors];do 2(apply bind_same;[apply reflexive|intro]).
 apply bind_same;[apply(CachedViewBlockOps.infer p q Ops)|intro].
 apply bind_same;[apply(CachedViewBlockOps.sort p q Ops)|intro].
 apply bind_same;[apply fields,Calls|intros[ks[nds[cur post]]]].
 cbn[fst snd];rewrite(SourceNestContextTwin.names ctxA ctxB Ctx),
 (SourceNestContextTwin.num_params ctxA ctxB Ctx),(SourceNestContextTwin.ctor ctxA ctxB Ctx).
 do 2(apply bind_same;[apply reflexive|intro]).
 apply bind_same;[apply IH|intro;apply reflexive].
Qed.
End CachedViewNestFields.
Print Assumptions CachedViewNestFields.fields.
Print Assumptions CachedViewNestFields.ctors.
