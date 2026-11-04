(** Full nested-positivity traversal respects pointwise environment lookup.
    The proof follows every container expansion and retains error results. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall BlockPositivity NestLookupContext.
Import ListNotations.
Unset Implicit Arguments.
Module NestLookupWalk.
Import BlockInstallation BlockPositivity NestLookupContext.
Definition Walks(r p:Walk):Prop:=forall prog dep kb e st,r prog dep kb e st=p prog dep kb e st.
Ltac step:=apply binds;[|intro].
Theorem fields:forall r p,Walks r p->forall prog base n j cur st,
  nestFields r prog base n j cur st=nestFields p prog base n j cur st.
Proof.
  intros r p hr prog base n;induction n;intros j cur st;cbn[nestFields];[reflexivity|].
  destruct cur;try reflexivity;step;[apply hr|];step;[apply IHn|reflexivity].
Qed.
Section Lookup.
Variables(ctx:NestCtx)(f g:Name->option ConstantInfo).
Hypothesis lookup:forall n,f n=g n.
Variables(o:CheckerOps)(env:Env).
Theorem ctors:forall r p,(forall e,Walks(r e)(p e))->forall prog hi us ds names holes cs st,
  nestCtors(withFind ctx f)o env r prog hi us ds names holes cs st=
  nestCtors(withFind ctx g)o env p prog hi us ds names holes cs st.
Proof.
  intros r p hr prog hi us ds names holes cs;induction cs as[|[cv nf]cs ih];intro st;cbn[nestCtors];[reflexivity|].
  step;[reflexivity|];step;[reflexivity|];step;[reflexivity|];step;[reflexivity|].
  apply binds;[apply fields,hr|intros[ks[nds[cur st']]]].
  step;[reflexivity|];step;[reflexivity|].
  rewrite(NestLookupContext.normal ctx f g);step;[apply ih|reflexivity].
Qed.
Theorem frame:forall r p,Walks r p->forall prog hi us ds np grp st,
  nestFrame(withFind ctx f)o env r prog hi us ds np grp st=
  nestFrame(withFind ctx g)o env p prog hi us ds np grp st.
Proof.
  intros;unfold nestFrame;step;[reflexivity|];step;[apply constructors;exact lookup|].
  step;[apply ctors;intro;assumption|reflexivity].
Qed.
Theorem new:forall r p,Walks r p->forall prog kb n us ds np cty st,
  nestContNew(withFind ctx f)o env r prog kb n us ds np cty st=
  nestContNew(withFind ctx g)o env p prog kb n us ds np cty st.
Proof.
  intros;unfold nestContNew;rewrite(mates ctx f g lookup).
  step;[apply grow;exact lookup|];step;[apply frame;assumption|reflexivity].
Qed.
Theorem key:forall r p,Walks r p->forall prog kb n us ds np cty st,
  nestContKey(withFind ctx f)o env r prog kb n us ds np cty st=
  nestContKey(withFind ctx g)o env p prog kb n us ds np cty st.
Proof.
  intros;unfold nestContKey;destruct(existsb _ _);[reflexivity|].
  change(rootParams(withFind ctx g)ds)with(rootParams(withFind ctx f)ds).
  destruct(andb _ _);[reflexivity|apply new;assumption].
Qed.
Theorem cont:forall r p,Walks r p->forall prog kb n us args st,
  nestCont(withFind ctx f)o env r prog kb n us args st=
  nestCont(withFind ctx g)o env p prog kb n us args st.
Proof.
  intros;unfold nestCont;rewrite(container ctx f g lookup);step;[reflexivity|].
  step;[reflexivity|];step;[reflexivity|];step;[reflexivity|].
  step;[apply instantiate;exact lookup|];step;[reflexivity|apply key;assumption].
Qed.
Theorem pos:forall fuel,Walks(nestPos o env(withFind ctx f)fuel)(nestPos o env(withFind ctx g)fuel).
Proof.
  intro fuel;induction fuel as[|fuel ih];intros prog dep kb e st;cbn[nestPos];[reflexivity|].
  step;[reflexivity|].
  change(ctxNames(withFind ctx g))with(ctxNames(withFind ctx f)).
  change(ctxNumParams(withFind ctx g))with(ctxNumParams(withFind ctx f)).
  change(hiAt(withFind ctx g)(length prog))with(hiAt(withFind ctx f)(length prog)).
  destruct(negb _);[reflexivity|].
  destruct a;cbn[getAppFn];try reflexivity.
  - step;[reflexivity|];rewrite(arity ctx f g lookup);reflexivity.
  - step;[reflexivity|];step;[apply cont;exact ih|reflexivity].
  - destruct(getAppFn a1);try reflexivity.
    + step;[reflexivity|];rewrite(arity ctx f g lookup);reflexivity.
    + step;[reflexivity|];step;[apply cont;exact ih|reflexivity].
  - step;[reflexivity|];step;[apply ih|reflexivity].
Qed.
Theorem root:forall holes css st,
  nestRoot o env(withFind ctx f)holes css st=nestRoot o env(withFind ctx g)holes css st.
Proof.
  intros holes css;induction css;intro st;cbn[nestRoot];[reflexivity|].
  step;[apply ctors;intro;apply pos|];step;[apply IHcss|reflexivity].
Qed.
Theorem seeds:forall ks st,nestSeeds o env(withFind ctx f)ks st=nestSeeds o env(withFind ctx g)ks st.
Proof.
  intro ks;induction ks as[|[k np]ks ih];intro st;cbn[nestSeeds];[reflexivity|].
  step;[apply instantiate;exact lookup|];step;[apply key,pos|apply ih].
Qed.
End Lookup.
End NestLookupWalk.
Print Assumptions NestLookupWalk.pos.
Print Assumptions NestLookupWalk.seeds.
