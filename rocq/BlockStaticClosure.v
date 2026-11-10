(** Executed general-block checks establish every syntactic invariant
    consumed by subsequent cached core calls, including stored nested pins
    and RHSs. No semantic model or restriction to flat blocks is needed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail
  SourceScopes SourceRecursorWitness InductiveStageScopes StoredRulesScopeInstall StoredRhsScopeInstall
  BlockProjectionScopes CachedStoredFrames CachedIotaFrames CachedBlockStatic BlockPassFrames.
Import ListNotations.
Unset Implicit Arguments.
Module BlockStaticClosure.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Module B:=InductiveBlocks.
Module P:=UniformBlockInstall.
Lemma classes:forall ops env raw rec q,P.checkBlockPass ops env raw rec=ret q->
  checkBlockClasses ops(P.passEnv q)(P.passShape q)(P.passParams q)(P.passCtors q)=ret(P.passReading q,P.passClasses q).
Proof.
  intros ops env raw rec q hr;unfold P.checkBlockPass in hr.
  apply bind_ok in hr as[[env1[cvs p]][hi hr]];apply bind_ok in hr as[[css sorts][hc hr]].
  apply bind_ok in hr as[[ctx holes][hctx hr]];apply bind_ok in hr as[[rd ms][hclasses hr]].
  apply bind_ok in hr as[[kinds[nfs st]][hp hr]];apply bind_ok in hr as[final[hs hr]].
  inversion hr;subst q;exact hclasses.
Qed.
Theorem generated:forall ops env1 env2 p params ctors rd initial table cvs nested block out,
  checkBlockClasses ops env1 p params ctors=ret(rd,initial)->CachedBlockStatic.Holds env2->
  genRecCheck ops env2 p nested params table rd initial cvs block=ret out->
  CachedBlockStatic.Holds(consBlockRecsT(Env_find env2)p 0 out env2).
Proof.
  intros ops env1 env2 p params ctors rd initial table cvs nested block out hc hs hr.
  destruct(SourceRecursorWitness.extract _ _ _ _ _ _ _ _ _ _ _ hr)as[g[pre[gens hf]]].
  destruct hf as[hp horiginal hk helim hparams hnp hslots hlevel hn hctors hminor hformers hprefix hpvalue ht hrr].
  constructor.
  - eapply InductiveStageScopes.recursors;[exact(CachedBlockStatic.scopes env2 hs)|exact ht|exact hrr].
  - exact(StoredRulesScopeInstall.accepted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc hn eq_refl hnp ht hrr(CachedBlockStatic.rules env2 hs)).
  - eapply StoredRhsScopeInstall.accepted;[exact hrr|exact(CachedBlockStatic.rhs env2 hs)].
  - apply(BlockProjectionScopes.same_tables env2);[apply BlockProjectionScopes.recursor_tables|exact(CachedBlockStatic.tables env2 hs)].
Qed.
Theorem tables:forall p entries env out,CachedBlockStatic.Holds env->P.checkBlockTables p entries env=ret out->CachedBlockStatic.Holds out.
Proof.
  intros p entries env out hs hr.
  assert(hfind:forall n,Env_find out n=Env_find env n)by(intro n;unfold Env_find;rewrite(P.checkBlockTables_constants _ _ _ _ hr);reflexivity).
  constructor.
  - intros n ci hf;apply(CachedBlockStatic.scopes env hs n ci);rewrite <-hfind;exact hf.
  - intros n cv mi rp rs hf;apply(CachedBlockStatic.rules env hs n cv mi rp rs);rewrite <-hfind;exact hf.
  - intros n cv mi rp rs hf;apply(CachedBlockStatic.rhs env hs n cv mi rp rs);rewrite <-hfind;exact hf.
  - eapply BlockProjectionScopes.batch;[exact(CachedBlockStatic.tables env hs)|exact hr].
Qed.
Theorem tail:forall ops env raw rec q block out,
  P.checkBlockPass ops env raw rec=ret q->CachedBlockStatic.Holds(P.passEnv q)->
  P.checkBlockTail ops block q=ret out->CachedBlockStatic.Holds out.
Proof.
  intros ops env raw rec q block out hp hs ht.
  destruct(P.checkBlockTail_run _ _ _ _ ht)as[sorts[recs[hi[hrec htable]]]].
  eapply tables;[|exact htable].
  eapply generated;[exact(classes _ _ _ _ _ hp)|exact(BlockPassFrames.constructors _ _ _ _ _ hp hs)|exact hrec].
Qed.
Theorem pass:forall ops env raw rec q,CachedBlockStatic.Holds env->P.checkBlockPass ops env raw rec=ret q->
  CachedBlockStatic.Holds(P.passEnv q).
Proof.
  intros ops env raw rec q hs hr;unfold P.checkBlockPass in hr.
  apply bind_ok in hr as[[env1[cvs p]][hi hr]];apply bind_ok in hr as[[css sorts][hc hr]].
  apply bind_ok in hr as[[ctx holes][hctx hr]];apply bind_ok in hr as[[rd ms][hclasses hr]].
  apply bind_ok in hr as[[kinds[nfs st]][hp hr]];apply bind_ok in hr as[final[hseed hr]].
  inversion hr;subst q;cbn[P.passEnv];eapply CachedBlockStatic.formers;[exact hs|exact hi].
Qed.
Theorem block:forall ops env decl p out,CachedBlockStatic.Holds env->P.checkBlock ops env decl p=ret out->CachedBlockStatic.Holds out.
Proof.
  intros ops env decl p out hs hr;destruct(P.checkBlock_run _ _ _ _ _ hr)as[hc[hn[q[hp ht]]]].
  eapply tail;[exact hp|eapply pass;[exact hs|exact hp]|exact ht].
Qed.
End BlockStaticClosure.
Print Assumptions BlockStaticClosure.block.
