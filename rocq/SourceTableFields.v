(** The executed projection-table installer consumes the constructed
    constructor equations and preserves old field equations. A batch uses
    only the constructors actually named by its source member records. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Semantics BlockParts BlockInstall BlockTail
  SourceTableModel SourceProjectionTypes SourceProjectionFields SourceConstructorFields.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTableFields.
Import BlockInstallation UniformBlockInstall.
Module B:=InductiveBlocks.
Section Fields.
Context{V:Type}{ST:SetTheory V}.
Theorem table:forall t c lps np nf sort guards cv env next cval,
  checkStructProjTable t c lps np nf sort guards cv env=ret next->
  SourceProjectionFields.Holds env cval->SourceConstructorFields.Law env cval c np nf->
  SourceProjectionFields.Holds next cval.
Proof.
  intros t c lps np nf sort guards cv env next cval hr old law.
  unfold checkStructProjTable in hr;apply bind_ok in hr as[bodies[hb hr]];
    apply bind_ok in hr as[[][hg hr]];apply bind_ok in hr as[[][hf hr]];
    apply bind_ok in hr as[[][hn hr]];inversion hr;subst next.
  intros n i entry hentry phi us xs hu hx hi hfire hslots hne.
  unfold Env_findProj,Env_findTable,Env_find in hentry;cbn[env_consts env_tables]in hentry;fold(Env_find env n)in hentry.
  destruct(Env_find env n)as[ci|]eqn:hfind;[|discriminate].
  cbn[find_table pt_structName]in hentry;destruct(Name_eqb t n)eqn:hname.
  - cbn[pt_numFields]in hentry;destruct(i<?nf);[|discriminate];inversion hentry;subst entry.
    cbn[ProjTable_entry pe_ctor pe_numParams pe_numFields]in hx,hi,hne|-*.
    exact(law phi us xs i hx hi hne).
  - apply(old n i entry);try assumption.
    unfold Env_findProj,Env_findTable;rewrite hfind;exact hentry.
Qed.
Definition Entries(env:Env)(cval:Name->(Name->nat)->V)(p:B.BlockShape)
  (entries:list(B.MemberShape*(list(ConstantVal*nat)*list(list Level)))):=
  forall ms cs sorts,In(ms,(cs,sorts))entries->forall cv nf,In(cv,nf)cs->
    SourceConstructorFields.Law env cval(cv_name cv)(B.bs_nP p)nf.
Theorem batch:forall p entries env next cval,
  checkBlockTables p entries env=ret next->SourceProjectionFields.Holds env cval->Entries env cval p entries->
  SourceProjectionFields.Holds next cval.
Proof.
  intros p entries;induction entries as[|[ms[ctors sortss]]rest ih];intros env next cval hr old laws;
    [inversion hr;subst;exact old|].
  cbn[checkBlockTables]in hr;apply bind_ok in hr as[mid[ht hr]].
  assert(constants:env_consts mid=env_consts env).
  { destruct ctors as[|[cv nf][|ctor more]];try solve[inversion ht;reflexivity].
    destruct sortss as[|sorts[|row rows]];try solve[inversion ht;reflexivity].
    destruct(B.ms_nIdx ms=?0);[exact(checkStructProjTable_constants _ _ _ _ _ _ _ _ _ _ ht)|inversion ht;reflexivity]. }
  apply(ih mid next cval hr).
  - destruct ctors as[|[cv nf][|ctor more]];try solve[inversion ht;subst;exact old].
    destruct sortss as[|sorts[|row rows]];try solve[inversion ht;subst;exact old].
    destruct(B.ms_nIdx ms=?0);[|inversion ht;subst;exact old].
    eapply table;[exact ht|exact old|].
    exact(laws ms[(cv,nf)][sorts](or_introl eq_refl)cv nf(or_introl eq_refl)).
  - intros ms' cs sorts hin cv nf hc.
    exact(SourceConstructorFields.same_constants env mid cval _ _ _ constants
      (laws ms' cs sorts(or_intror hin)cv nf hc)).
Qed.
End Fields.
End SourceTableFields.
Print Assumptions SourceTableFields.batch.
