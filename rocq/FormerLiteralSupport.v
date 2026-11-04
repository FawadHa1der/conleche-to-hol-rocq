(** Literal signature dependencies cannot be introduced solely by the
    temporary former declarations. Constructor/function signature pins have
    nonsort residuals, while every new former has a sort residual. Old stored
    type support then supplies the List, Char, String and Nat dependencies. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity FormerCheckFacts FormerLookupFacts
  AcceptedNameContext CoreLiterals LiteralSound.
Import ListNotations.
Unset Implicit Arguments.
Module FormerLiteralSupport.
Import BlockInstallation BlockPositivity CoreLiterals.
Definition nonSort e:=match snd(InductiveBlocks.piBinders e)with ESort _=>false|_=>true end.
Section Former.
Variables(ops:CheckerOps)(env0 env1:Env)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)
  (cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr).
Hypothesis accepted:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis unique:NoDup(ctxNames ctx).
Lemma stored_sort:forall cv,In cv cvs->nonSort(cv_type cv)=false.
Proof.
  intros cv hc;apply In_nth_error in hc as[j hj].
  destruct(proj2(proj2(proj2(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ accepted)))j cv hj)as[ms[hms[ht hs]]].
  destruct(checkBlockTele_shape _ _ _ _ _ _ ht)as[h1[h2[h3[ds hd]]]].
  destruct(InductiveBlocks.stripPis_rebuild _ _ _ _ hd)as[hl he];unfold nonSort;rewrite <-he,FormerCheckFacts.piBinders_mkPis_sort;reflexivity.
Qed.
Theorem nonsort_back:forall name ci,Env_find env1 name=Some ci->nonSort(cv_type(toConstantVal ci))=true->Env_find env0 name=Some ci.
Proof.
  intros name ci hc ht;destruct(Name_mem name(ctxNames ctx))eqn:hn.
  - apply FormerCheckFacts.name_mem_true in hn.
    rewrite <-(AcceptedNameContext.names _ _ _ _ _ _ _ _ _ accepted context_run)in hn.
    apply in_map_iff in hn as[cv[he hi]];subst name;pose proof(stored_sort cv hi)as hs.
    apply In_nth_error in hi as[j hj].
    pose proof(FormerLookupFacts.lookup cvs p isRec 0 env0 ltac:(rewrite(AcceptedNameContext.names _ _ _ _ _ _ _ _ _ accepted context_run);exact unique)j cv hj)as hf.
    rewrite <-(AcceptedNameContext.output _ _ _ _ _ _ _ accepted),hc in hf;inversion hf;subst ci;cbn[toConstantVal]in ht;congruence.
  - rewrite(AcceptedNameContext.back _ _ _ _ _ _ _ _ _ accepted context_run name hn)in hc;exact hc.
Qed.
Hypothesis old_types:forall name ci,Env_find env0 name=Some ci->constsResolve env0(cv_type(toConstantVal ci))=true.
Theorem nat_guard_old:natLitSupported env1=true->forallb(resolved env0)[natName;natZeroName;natSuccName]=true.
Proof.
  intro hg;destruct(LiteralSound.nat_guard env1 hg)as[hn[[cz[hz[hpz htz]]][cs[hs[hps hts]]]]].
  assert(hz0:Env_find env0 natZeroName=Some cz)by(apply(nonsort_back _ _ hz);rewrite htz;reflexivity).
  assert(hs0:Env_find env0 natSuccName=Some cs)by(apply(nonsort_back _ _ hs);rewrite hts;reflexivity).
  pose proof(old_types _ _ hz0)as hnat;rewrite htz in hnat;cbn[constsResolve]in hnat.
  cbn[forallb];rewrite hnat;unfold resolved;rewrite hz0,hs0;reflexivity.
Qed.
Theorem str_guard_old:strLitSupported env1=true->forallb(resolved env0)InductiveBlocks.litGuardNames=true.
Proof.
  intro hg;destruct(LiteralSound.str_guard env1 hg)as[hn[ht[hsl[hlist[hnil[hcons[hchar hcn]]]]]]].
  destruct hsl as[csl[hsl[hpsl htsl]]],hnil as[cn[pn[hnil[hpn htnil]]]],
    hcons as[cc[pc[hcons[hpc htcons]]]],hcn as[co[hcn[hpcn htcn]]].
  assert(hsl0:Env_find env0 stringOfListName=Some csl)by(apply(nonsort_back _ _ hsl);rewrite htsl;reflexivity).
  assert(hnil0:Env_find env0 listNilName=Some cn)by(apply(nonsort_back _ _ hnil);rewrite htnil;reflexivity).
  assert(hcons0:Env_find env0 listConsName=Some cc)by(apply(nonsort_back _ _ hcons);rewrite htcons;reflexivity).
  assert(hcn0:Env_find env0 charOfNatName=Some co)by(apply(nonsort_back _ _ hcn);rewrite htcn;reflexivity).
  pose proof(old_types _ _ hsl0)as hdeps;rewrite htsl in hdeps;cbn[constsResolve]in hdeps.
  repeat rewrite andb_true_iff in hdeps;destruct hdeps as[[hlist0 hchar0]hstring0].
  pose proof(nat_guard_old hn)as hnat;cbn[forallb]in hnat;repeat rewrite andb_true_iff in hnat;destruct hnat as[hN[hZ[hS _]]].
  change(resolved env0(NStr NAnon[83;116;114;105;110;103])=true)in hstring0.
  unfold InductiveBlocks.litGuardNames;cbn[forallb];rewrite hN,hZ,hS,hlist0,hchar0,hstring0.
  unfold resolved;rewrite hsl0,hnil0,hcons0,hcn0;reflexivity.
Qed.
End Former.
End FormerLiteralSupport.
Print Assumptions FormerLiteralSupport.str_guard_old.
