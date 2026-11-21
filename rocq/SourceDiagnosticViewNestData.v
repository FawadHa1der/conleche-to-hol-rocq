(** Pure container instantiation and group/context construction preserve
    their exact results at pointwise equal nested contexts. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockLookupCongruence SourceNestContextTwin SourceDiagnosticResult SourceDiagnosticBlockData.
Unset Implicit Arguments.
Module SourceDiagnosticViewNestData.
Import BlockInstallation BlockPositivity SourceDiagnosticBlockData.
Module R:=SourceDiagnosticResult.
Lemma bind_same A B(x y:R.Result A)(f g:A->R.Result B):x=y->(forall a,f a=g a)->R.bind x f=R.bind y g.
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
Theorem uniform_ok cv:BlockPositivity.nestUniformOk a cv=BlockPositivity.nestUniformOk b cv.
Proof.
 unfold BlockPositivity.nestUniformOk,BlockPositivity.nestRootCanon;
 rewrite(SourceNestContextTwin.names a b Ctx),(SourceNestContextTwin.lps a b Ctx),
 (SourceNestContextTwin.num_params a b Ctx),(SourceNestContextTwin.hi a b Ctx);reflexivity.
Qed.
Theorem bad cs:firstBad a cs=firstBad b cs.
Proof. induction cs;[reflexivity|];cbn[firstBad];rewrite uniform_ok,IHcs;reflexivity. Qed.
Theorem bad_group css:firstBadGroup a css=firstBadGroup b css.
Proof. induction css;[reflexivity|];cbn[firstBadGroup];rewrite bad,IHcss;reflexivity. Qed.
Theorem uniform css:nestUniform a css=nestUniform b css.
Proof. unfold nestUniform;rewrite bad_group;reflexivity. Qed.
End Contexts.
End SourceDiagnosticViewNestData.
Print Assumptions SourceDiagnosticViewNestData.instance.
Print Assumptions SourceDiagnosticViewNestData.grow.
Print Assumptions SourceDiagnosticViewNestData.uniform.
