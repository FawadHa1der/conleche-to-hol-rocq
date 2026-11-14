(** Pure container instantiation and group/context construction preserve
    their exact results at pointwise equal nested contexts. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockLookupCongruence SourceNestContextTwin.
Unset Implicit Arguments.
Module SourceNestContextReads.
Import BlockInstallation BlockPositivity.
Lemma bind_same A B(x y:Result A)(f g:A->Result B):x=y->(forall a,f a=g a)->bind x f=bind y g.
Proof. intros<- Next;destruct x;[reflexivity|apply Next]. Qed.
Section Contexts.
Variables(a b:NestCtx).
Hypothesis Ctx:SourceNestContextTwin.Equal a b.
Theorem instance hi key:nestInstType a hi key=nestInstType b hi key.
Proof.
 unfold nestInstType;rewrite(SourceNestContextTwin.read a b Ctx).
 apply bind_same;[reflexivity|intro cv].
 do 4(apply bind_same;[reflexivity|intro]).
 rewrite(SourceNestContextTwin.names a b Ctx),(SourceNestContextTwin.num_params a b Ctx),
 (SourceNestContextTwin.sort a b Ctx);reflexivity.
Qed.
Theorem group np cs:nestGroupCtors a np cs=nestGroupCtors b np cs.
Proof.
 induction cs as[|c cs IH];[reflexivity|].
 cbn[nestGroupCtors];rewrite(SourceNestContextTwin.container a b Ctx).
 apply bind_same;[reflexivity|intro];apply bind_same;[reflexivity|intro].
 apply bind_same;[exact IH|intro;reflexivity].
Qed.
Theorem grow hi us ds cs:forall grp,nestGrowGroup a hi us ds cs grp=nestGrowGroup b hi us ds cs grp.
Proof.
 induction cs as[|c cs IH];intro grp;[reflexivity|].
 cbn[nestGrowGroup];apply bind_same;[apply instance|intro;apply IH].
Qed.
Lemma option_map A B(f g:A->option B):(forall x,f x=g x)->forall xs,optionMapM f xs=optionMapM g xs.
Proof.
 intros Equal xs;induction xs;[reflexivity|].
 cbn[optionMapM];apply BlockLookupCongruence.options;[apply Equal|intro;rewrite IHxs;reflexivity].
Qed.
Theorem holes:nestHoles a=nestHoles b.
Proof.
 unfold nestHoles;rewrite(SourceNestContextTwin.names a b Ctx),
 (SourceNestContextTwin.num_params a b Ctx),(SourceNestContextTwin.params a b Ctx).
 apply option_map;intro i;rewrite(SourceNestContextTwin.read a b Ctx);reflexivity.
Qed.
Theorem seed hs i us ds np:nestSeedOf a hs i us ds np=nestSeedOf b hs i us ds np.
Proof.
 unfold nestSeedOf;rewrite(SourceNestContextTwin.names a b Ctx),(SourceNestContextTwin.lps a b Ctx),
 (SourceNestContextTwin.params a b Ctx),(SourceNestContextTwin.num_params a b Ctx);reflexivity.
Qed.
End Contexts.
End SourceNestContextReads.
Print Assumptions SourceNestContextReads.instance.
Print Assumptions SourceNestContextReads.grow.
Print Assumptions SourceNestContextReads.holes.
