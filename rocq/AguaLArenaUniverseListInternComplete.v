(** The real lit_hash call supplies the fingerprint to every lookup and
    checked insertion branch of the full universe-list interner. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPoolReadback AguaLArenaUniverseListRecord
 AguaLArenaStringReadCode AguaLArenaLitHashFunction AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListReadModel AguaLArenaUniverseListMatchCode AguaLArenaUniverseListFindCode AguaLArenaUniverseListPushCode
 AguaLArenaUniverseListInternCode AguaLArenaUniverseListInternTail AguaLArenaUniverseListInternOutcome.
Import ListNotations X64Words AguaL AguaLArenaPoolReadback AguaLArenaUniverseListRecord
 AguaLArenaStringReadCode AguaLArenaLitHashFunction AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore
 AguaLArenaUniverseListReadModel AguaLArenaUniverseListMatchCode AguaLArenaUniverseListFindCode AguaLArenaUniverseListPushCode
 AguaLArenaUniverseListInternCode AguaLArenaUniverseListInternTail AguaLArenaUniverseListInternOutcome.
Unset Implicit Arguments.
Module AguaLArenaUniverseListInternComplete.
Definition universeListInternHashState s:=setLoc s 2(universeListHash(poolWords(heap s)(locals s 0)(locals s 1))).
Local Opaque U W universeListHash universeListParam.
Theorem universe_list_intern_hash p hashName fuel s r final:lookup p hashName=Some exactLitHash->
 step p(exec p fuel)(universeListInternHash hashName)s=Ok(r,final)->r=Normal /\final=universeListInternHashState s.
Proof.
 intro Lookup;cbn[universeListInternHash step evalArgs evalE bind].
 destruct(invoke p(exec p fuel)hashName[locals s 0;locals s 1]s)as[[values mid]|err]eqn:Call;cbn[bind];[|discriminate].
 destruct(lit_hash_invoke p hashName fuel s(locals s 0)(locals s 1)values mid Lookup Call)as[Values State].
 subst values mid;intro Run;injection Run as Signal Output;subst r final;split;[reflexivity|].
 unfold universeListInternHashState;rewrite universe_list_hash_slice;reflexivity.
Qed.
Theorem universe_list_intern_body p fuel table hashName findName matchName eqName pushName pb sb s on persistent scratch r final:
 UniverseListColumns(heap s)on persistent scratch->lookup p hashName=Some exactLitHash->
 lookup p eqName=Some exactLimbsEq->lookup p matchName=Some(exactUniverseListMatch eqName)->
 lookup p findName=Some(exactUniverseListFind matchName)->lookup p pushName=Some(completeUniverseListPush table)->
 step p(exec p fuel)(universeListInternBody hashName findName pushName pb sb)s=Ok(r,final)->
 exists value,r=Returned[value] /\UniverseListInternOutcome pb sb(poolWords(heap s)(locals s 0)(locals s 1))
 (universeListParam table(heap s)(locals s 0)(locals s 1))(heap s)on persistent scratch value(heap final).
Proof.
 intros Store Hash Eq Match Find Push Run;cbn[universeListInternBody step]in Run.
 destruct(step p(exec p fuel)(universeListInternHash hashName)s)as[[sig mid]|err]eqn:H;cbn[bind]in Run;[|discriminate].
 destruct(universe_list_intern_hash p hashName fuel s sig mid Hash H)as[Signal Output];subst sig mid;cbn[bind]in Run.
 exact(universe_list_intern_tail p fuel table findName matchName eqName pushName pb sb(universeListInternHashState s)
 on persistent scratch r final eq_refl Store Eq Match Find Push Run).
Qed.
End AguaLArenaUniverseListInternComplete.
Print Assumptions AguaLArenaUniverseListInternComplete.universe_list_intern_body.
