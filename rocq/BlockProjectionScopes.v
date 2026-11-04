(** The actual projection-table guard establishes raw body scopes.
    A table-list invariant is preserved even when later declarations make
    previously hidden names resolvable. Thus the invariant safely implies
    the source shifting requirement for every successful projection lookup. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail FormerCheckFacts.
Import ListNotations.
Unset Implicit Arguments.
Module BlockProjectionScopes.
Import BlockInstallation BlockRecursors GeneratedRecursorCheck UniformBlockInstall.
Definition TableScope(tbl:ProjTable):Prop:=
  length(pt_bodies tbl)=pt_numFields tbl /\forall b,In b(pt_bodies tbl)->
    hasFvar b=false /\allLevelParamsDefined(pt_levelParams tbl)b=true /\looseBVarsBounded(pt_numParams tbl+1)b=true.
Definition Scoped(env:Env):Prop:=forall tbl,In tbl(env_tables env)->TableScope tbl.
Lemma empty:Scoped Env_empty.
Proof. intros tbl ht;contradiction. Qed.
Lemma same_tables:forall env env',env_tables env'=env_tables env->Scoped env->Scoped env'.
Proof. intros env env' he hs tbl ht;apply hs;rewrite <-he;exact ht. Qed.
Lemma constant:forall env ci,Scoped env->Scoped(mkEnv(ci::env_consts env)(env_tables env)).
Proof. intros;exact H. Qed.
Lemma table_found:forall tables name tbl,find_table tables name=Some tbl->In tbl tables.
Proof.
  induction tables as[|t ts ih];intros name tbl hf;[discriminate|].
  cbn[find_table]in hf;destruct(Name_eqb(pt_structName t)name);[inversion hf;left;reflexivity|right;exact(ih name tbl hf)].
Qed.
Theorem projection:forall env,Scoped env->forall name i entry,Env_findProj env name i=Some entry->
  hasFvar(pe_body entry)=false /\allLevelParamsDefined(pe_levelParams entry)(pe_body entry)=true /\
    looseBVarsBounded(pe_numParams entry+1)(pe_body entry)=true.
Proof.
  intros env hs name i entry hf;unfold Env_findProj,Env_findTable in hf;
    destruct(Env_find env name);[|discriminate];destruct(find_table(env_tables env)name)as[tbl|]eqn:ht;[|discriminate].
  destruct(i <? pt_numFields tbl)eqn:hi;[|discriminate];inversion hf;subst entry.
  destruct(hs tbl(table_found _ _ _ ht))as[hlen hb];apply Nat.ltb_lt in hi;cbn[ProjTable_entry pe_body pe_levelParams pe_numParams].
  apply hb;apply nth_In;rewrite hlen;exact hi.
Qed.
Theorem projection_closed:forall env,Scoped env->forall name i entry,Env_findProj env name i=Some entry->hasFvar(pe_body entry)=false.
Proof. intros;exact(proj1(projection env H name i entry H0)). Qed.
Theorem checked:forall t c lps np nf sort guards cv env out,
  Scoped env->checkStructProjTable t c lps np nf sort guards cv env=ret out->Scoped out.
Proof.
  intros t c lps np nf sort guards cv env out hs hr;unfold checkStructProjTable in hr.
  apply bind_ok in hr as[bodies[ho hr]];apply bind_ok in hr as[[][hg hr]];
    apply bind_ok in hr as[[][hf hr]];apply bind_ok in hr as[[][hn hr]];inversion hr;subst out.
  apply guard_ok in hg as[hg _];apply andb_true_iff in hg as[hlen hguards];apply Nat.eqb_eq in hlen.
  intros tbl[he|he];[subst tbl|exact(hs tbl he)];split;[exact hlen|].
  intros b hb;pose proof(proj1(forallb_forall _ _)hguards b hb)as hh.
  repeat rewrite andb_true_iff in hh;destruct hh as[[[hfree hdefined]hresolve]hbound];apply negb_true_iff in hfree;auto.
Qed.
Theorem batch:forall p entries env out,Scoped env->checkBlockTables p entries env=ret out->Scoped out.
Proof.
  intros p entries;induction entries as[|[ms[ctors sortss]]rest ih];intros env out hs hr.
  - inversion hr;subst;exact hs.
  - cbn[checkBlockTables]in hr;apply bind_ok in hr as[env'[ht hr]];apply(ih env' out);[|exact hr].
    destruct ctors as[|[cv nf][|c cs]];try(inversion ht;subst;exact hs).
    destruct sortss as[|sorts[|ss sss]];try(inversion ht;subst;exact hs).
    destruct(InductiveBlocks.ms_nIdx ms =? 0);[eapply checked;eassumption|inversion ht;subst;exact hs].
Qed.
Lemma recursor_tables:forall out find p i env,env_tables(consBlockRecsT find p i out env)=env_tables env.
Proof. induction out as[|[cv[m rhss]]out ih];intros;[reflexivity|cbn[consBlockRecsT];rewrite ih;reflexivity]. Qed.
Lemma pass_tables:forall ops env p rec q,checkBlockPass ops env p rec=ret q->env_tables(passEnv q)=env_tables env.
Proof.
  intros ops env p rec q hr;unfold checkBlockPass in hr.
  apply bind_ok in hr as[[env1[cvs p1]][hi hr]];apply bind_ok in hr as[[ctors sortss][hc hr]];
    apply bind_ok in hr as[[ctx holes][hx hr]];apply bind_ok in hr as[[rd classes][hclasses hr]];
    apply bind_ok in hr as[[kinds[nfs st]][hpos hr]];apply bind_ok in hr as[st'[hst hr]];inversion hr;subst q.
  destruct(FormerCheckFacts.checkBlockInds_runs _ _ _ _ _ _ _ hi)as[a[rest[b[s[qs[h1[h2[h3[h4[h5[h6 he]]]]]]]]]]].
  cbn[passEnv];rewrite he;apply InductiveBlocks.consBlockInds_tables.
Qed.
Theorem tail:forall ops block q out,Scoped(passEnv q)->checkBlockTail ops block q=ret out->Scoped out.
Proof.
  intros ops block q out hs hr;destruct(checkBlockTail_run _ _ _ _ hr)as[sorts[recs[hi[hrec htable]]]].
  eapply batch;[|exact htable].
  apply(same_tables(passEnv q));[rewrite recursor_tables,InductiveBlocks.consBlockCtors_tables;reflexivity|exact hs].
Qed.
Theorem block:forall ops env decl p out,Scoped env->checkBlock ops env decl p=ret out->Scoped out.
Proof.
  intros ops env decl p out hs hr;destruct(checkBlock_run _ _ _ _ _ hr)as[hc[hn[q[hp ht]]]].
  apply(tail ops decl q out);[apply(same_tables env);[exact(pass_tables _ _ _ _ _ hp)|exact hs]|exact ht].
Qed.
Theorem inductive:forall ops env decl np out,Scoped env->checkInductive ops env decl np=ret out->Scoped out.
Proof.
  intros ops env decl np out hs hr;destruct(checkInductive_run _ _ _ _ _ hr)as[p[hp hb]];eapply block;eassumption.
Qed.
End BlockProjectionScopes.
Print Assumptions BlockProjectionScopes.inductive.
Print Assumptions BlockProjectionScopes.projection_closed.
