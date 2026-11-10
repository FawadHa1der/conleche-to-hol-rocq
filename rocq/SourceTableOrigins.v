(** Every newly visible projection entry comes from one of the actual
    singleton, nonindexed source table branches. Old entries remain
    distinguishable even when the final table list has several new rows. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockTail SourceTableModel.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTableOrigins.
Import BlockInstallation UniformBlockInstall.
Module B:=InductiveBlocks.
Definition FromConstructor(entry:ProjEntry)(c:Name)(np nf:nat):=
  pe_ctor entry=c /\pe_numParams entry=np /\pe_numFields entry=nf.
Theorem table:forall t c lps np nf sort guards cv env next,
  checkStructProjTable t c lps np nf sort guards cv env=ret next->forall n i entry,
  Env_findProj next n i=Some entry->Env_findProj env n i=Some entry\/FromConstructor entry c np nf.
Proof.
  intros t c lps np nf sort guards cv env next hr n i entry he.
  unfold checkStructProjTable in hr;apply bind_ok in hr as[bodies[hb hr]];
    apply bind_ok in hr as[[][hg hr]];apply bind_ok in hr as[[][hf hr]];
    apply bind_ok in hr as[[][hn hr]];inversion hr;subst next.
  unfold Env_findProj,Env_findTable,Env_find in he;cbn[env_consts env_tables]in he;fold(Env_find env n)in he.
  destruct(Env_find env n)as[ci|]eqn:hfind;[|discriminate].
  cbn[find_table pt_structName]in he;destruct(Name_eqb t n).
  - destruct(i<?pt_numFields(mkProjTable t lps np c nf sort bodies guards));[|discriminate];
      inversion he;right;repeat split;reflexivity.
  - left;unfold Env_findProj,Env_findTable;rewrite hfind;exact he.
Qed.
Definition EntryOf(p:B.BlockShape)(entries:list(B.MemberShape*(list(ConstantVal*nat)*list(list Level))))entry:=
  exists ms cv nf sorts,In(ms,([(cv,nf)],[sorts]))entries /\FromConstructor entry(cv_name cv)(B.bs_nP p)nf.
Theorem batch:forall p entries env next,
  checkBlockTables p entries env=ret next->forall n i entry,
  Env_findProj next n i=Some entry->Env_findProj env n i=Some entry\/EntryOf p entries entry.
Proof.
  intros p entries;induction entries as[|[ms[ctors sortss]]rest ih];intros env next hr n i entry he.
  - inversion hr;left;exact he.
  - cbn[checkBlockTables]in hr;apply bind_ok in hr as[mid[ht hr]].
    destruct(ih mid next hr n i entry he)as[hm|[ms'[cv[nf[sorts[hin hf]]]]]].
    + destruct ctors as[|[cv nf][|ctor more]];try solve[inversion ht;subst;left;exact hm].
      destruct sortss as[|sorts[|row rows]];try solve[inversion ht;subst;left;exact hm].
      destruct(B.ms_nIdx ms=?0);[|inversion ht;subst;left;exact hm].
      destruct(table _ _ _ _ _ _ _ _ _ _ ht n i entry hm)as[hold|hf];[left;exact hold|].
      right;exists ms,cv,nf,sorts;split;[left;reflexivity|exact hf].
    + right;exists ms',cv,nf,sorts;split;[right;exact hin|exact hf].
Qed.
End SourceTableOrigins.
Print Assumptions SourceTableOrigins.batch.
