(** Operational deep name absence. Stored syntax is required only when
    its named head can actually occur in a name-free input; projection
    tags are ignored exactly as in upstream occDeep. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall MemberNameSyntax ListInstantiation BulkFold CoreReduction.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNameFreeSyntax.
Import BlockInstallation.
Definition R names e:=MemberNameSyntax.occDeep names e=false.
Lemma levels:forall e names ks us,MemberNameSyntax.occDeep names(instantiateLevels ks us e)=MemberNameSyntax.occDeep names e.
Proof. exact MemberNameSyntax.levels. Qed.
Lemma abstract:forall e names i k,R names e->R names(abstract1 e i k).
Proof. exact MemberNameSyntax.abstract. Qed.
Lemma instantiate:forall names e v k,R names e->R names v->R names(instantiate1 e v k).
Proof. intros;apply MemberNameSyntax.instantiate;assumption. Qed.
Lemma bulk:forall e xs names k,R names e->Forall(R names)xs->R names(ListInstantiation.instantiateList e xs k).
Proof.
  intros e xs;revert e;induction xs as[|a xs ih];intros e names k he hx;[exact he|].
  inversion hx;subst;rewrite BulkFold.cons;apply instantiate;[apply ih;assumption|assumption].
Qed.
Lemma app:forall names f a,R names(EApp f a)<->R names f/\R names a.
Proof. intros;apply orb_false_iff. Qed.
Lemma head:forall e names,R names e->R names(getAppFn e).
Proof. exact MemberNameSyntax.app_head. Qed.
Lemma head_name:forall e names n us,R names e->getAppFn e=EConst n us->Name_mem n names=false.
Proof. intros e names n us free h;pose proof(head e names free)as hh;rewrite h in hh;exact hh. Qed.
Lemma args:forall e names,R names e->Forall(R names)(getAppArgs e).
Proof. intros;apply Forall_forall;exact(MemberNameSyntax.app_args e names H). Qed.
Lemma apps:forall xs names f,R names f->Forall(R names)xs->R names(mkAppN f xs).
Proof. exact MemberNameSyntax.apps. Qed.
Lemma first:forall xs names n,Forall(R names)xs->Forall(R names)(firstn n xs).
Proof. intros xs names n;revert xs;induction n;intros xs hx;[constructor|destruct xs;[constructor|inversion hx;subst;constructor;[assumption|apply IHn;assumption]]]. Qed.
Lemma skip:forall xs names n,Forall(R names)xs->Forall(R names)(skipn n xs).
Proof. intros xs names n;revert xs;induction n;intros xs hx;[exact hx|destruct xs;[constructor|inversion hx;subst;apply IHn;assumption]]. Qed.
Lemma nth:forall xs names n,Forall(R names)xs->R names(List.nth n xs(EBVar 0)).
Proof. induction xs;intros names n hx;destruct n;try reflexivity;inversion hx;subst;[assumption|apply IHxs;assumption]. Qed.
Definition Types env names:=forall c ci,Env_find env c=Some ci->Name_mem c names=false->R names(cv_type(toConstantVal ci)).
Definition Values env names:=forall c cv v hint,Env_find env c=Some(CIDefn cv v hint)->Name_mem c names=false->R names v.
Definition Rules env names:=forall c cv mi rp rules,Env_find env c=Some(CIRec cv mi rp rules)->Name_mem c names=false->Forall(fun rule=>R names(rr_rhs rule))rules.
Definition Projections env names:=forall n i entry,Env_findProj env n i=Some entry->R names(pe_body entry).
Definition Constructors env names:=forall c cv np nf,Env_find env c=Some(CICtor cv np nf)->Name_mem c names=false.
Record Calls env names(r:CoreReduction.Calls):Prop:={
  core:forall cheap d e v,R names e->CoreReduction.whnfCore r cheap env d e=ret v->R names v;
  normal:forall d e v,R names e->CoreReduction.whnf r env d e=ret v->R names v;
  full:forall d e v,R names e->CoreReduction.infer r env d e=ret v->R names v;
  io:forall d e v,R names e->CoreReduction.inferIO r env d e=ret v->R names v
}.
End SourceNameFreeSyntax.
Print Assumptions SourceNameFreeSyntax.bulk.
