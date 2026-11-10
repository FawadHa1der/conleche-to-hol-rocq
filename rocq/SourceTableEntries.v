(** Every newly visible entry retains the exact constructor, field body,
    universe guard and singleton/nonindexed source row which generated it. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockTail.
Import ListNotations BlockInstallation UniformBlockInstall.
Unset Implicit Arguments.
Module SourceTableEntries.
Module B:=InductiveBlocks.
Definition Generated(t c:Name)(lps:list Name)(np nf:nat)(sort:Level)(guards:list Level)(cv:ConstantVal)
  (name:Name)(i:nat)(entry:ProjEntry):Prop:=name=t /\i<nf /\exists bodies,
  structProjBodies t np nf(cv_type cv)=Some bodies /\length bodies=nf /\
  entry=ProjTable_entry(mkProjTable t lps np c nf sort bodies guards)i.
Theorem table:forall t c lps np nf sort guards cv env next,
  checkStructProjTable t c lps np nf sort guards cv env=ret next->forall name i entry,
  Env_findProj next name i=Some entry->Env_findProj env name i=Some entry\/
    Generated t c lps np nf sort guards cv name i entry.
Proof.
  intros t c lps np nf sort guards cv env next hr name i entry he.
  unfold checkStructProjTable in hr;apply bind_ok in hr as[bodies[hb hr]];
    apply bind_ok in hr as[[][hg hr]];apply bind_ok in hr as[[][hf hr]];
    apply bind_ok in hr as[[][hn hr]];inversion hr;subst next.
  apply unwrap_ok in hb;apply guard_ok in hg as[hg _];apply andb_true_iff in hg as[hlen hguard];apply Nat.eqb_eq in hlen.
  unfold Env_findProj,Env_findTable,Env_find in he;cbn[env_consts env_tables]in he;fold(Env_find env name)in he.
  destruct(Env_find env name)as[ci|]eqn:hfind;[|discriminate].
  cbn[find_table pt_structName]in he;destruct(Name_eqb t name)eqn:ht.
  - apply Name_eqb_eq in ht;destruct(i<?pt_numFields(mkProjTable t lps np c nf sort bodies guards))eqn:hi;[|discriminate].
    apply Nat.ltb_lt in hi;inversion he;right;split;[symmetry;exact ht|split;[exact hi|exists bodies;repeat split;assumption]].
  - left;unfold Env_findProj,Env_findTable;rewrite hfind;exact he.
Qed.
Definition EntryOf(p:B.BlockShape)(entries:list(B.MemberShape*(list(ConstantVal*nat)*list(list Level))))name i entry:=
  exists ms cv nf sorts,In(ms,([(cv,nf)],[sorts]))entries /\B.ms_nIdx ms=0 /\
  Generated(cv_name(B.ms_cvT ms))(cv_name cv)(B.blockLps p)(B.bs_nP p)nf(B.bs_resSort p)
    (structProjGuards(cv_type cv)(B.bs_nP p)nf sorts)cv name i entry.
Theorem batch:forall p entries env next,
  checkBlockTables p entries env=ret next->forall name i entry,
  Env_findProj next name i=Some entry->Env_findProj env name i=Some entry\/EntryOf p entries name i entry.
Proof.
  intros p entries;induction entries as[|[ms[ctors sortss]]rest ih];intros env next hr name i entry he.
  - inversion hr;left;exact he.
  - cbn[checkBlockTables]in hr;apply bind_ok in hr as[mid[ht hr]].
    destruct(ih mid next hr name i entry he)as[hm|[ms'[cv[nf[sorts[hin[hidx hg]]]]]]].
    + destruct ctors as[|[cv nf][|ctor more]];try solve[inversion ht;subst;left;exact hm].
      destruct sortss as[|sorts[|row rows]];try solve[inversion ht;subst;left;exact hm].
      destruct(B.ms_nIdx ms=?0)eqn:hi;[|inversion ht;subst;left;exact hm].
      destruct(table _ _ _ _ _ _ _ _ _ _ ht name i entry hm)as[hold|hg];[left;exact hold|].
      right;exists ms,cv,nf,sorts;split;[left;reflexivity|split;[apply Nat.eqb_eq;exact hi|exact hg]].
    + right;exists ms',cv,nf,sorts;split;[right;exact hin|split;assumption].
Qed.
End SourceTableEntries.
Print Assumptions SourceTableEntries.batch.
