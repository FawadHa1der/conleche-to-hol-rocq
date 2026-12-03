(** Bounded-support transport for the numeric-name cons map. Nat payloads
    remain unbounded in the concrete typed store. There is deliberately no
    global injectivity claim for Nat -> UInt64. Instead each stored cons
    key is shown bounded from full NWFAt.consP/consS and the actual node
    representability invariant NStoreNumbersFit. Even duplicate/shadowed
    association-list entries are covered: membership gives SOME lookup
    hit for that same key, without claiming the member's value is returned.

    This supplies the finite-map analogue of pinned NNumRefine.lean's
    NnRecRel/nnumMatchOK obligations. Physical FNV remains independent of
    the name derived-hash primitives. No String or slice claim is made. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaTableMap
 AguaLArenaPairFind AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations
 AguaLArenaTypedNameProjection AguaLArenaTypedNameWF AguaLArenaTypedInternProjection.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaTableMap
 AguaLArenaPairFind AguaLArenaTypedNameLevelStore AguaLArenaTypedNameOperations
 AguaLArenaTypedNameProjection AguaLArenaTypedNameWF AguaLArenaTypedInternProjection.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedNameNumberKeys.

Definition NumberKeyFits (key:handle NameKind*nat) : Prop := NameNumberFits(snd key).
Definition NumberEntriesFit (xs:list((handle NameKind*nat)*handle NameKind)) : Prop :=
 forall key h,In(key,h)xs -> NumberKeyFits key.

Lemma find_entry_present A I (eq:A->A->bool) key (value:I) xs :
 EqbLaw eq -> In(key,value)xs -> exists found,findEntry eq key xs=Some found.
Proof.
 intro Law;induction xs as[|[a i]rest IH];intro Member;[contradiction|].
 cbn[findEntry];destruct(eq key a)eqn:Same.
 - exists i;reflexivity.
 - destruct Member as[Head|Tail].
   + injection Head as Keys Values;subst a i.
     rewrite(AguaLArenaTable.eqb_refl Law key)in Same;discriminate.
   + exact(IH Tail).
Qed.

Theorem word_number_fits num : NameNumberFits(Z.to_nat(U num)).
Proof.
 unfold NameNumberFits;rewrite Z2Nat.id by(exact(proj1(U_range num))).
 exact(proj2(U_range num)).
Qed.
Theorem word_number_encode num : W(Z.of_nat(Z.to_nat(U num)))=num.
Proof. rewrite Z2Nat.id by(exact(proj1(U_range num)));apply W_U. Qed.

Lemma bounded_number_equality n m : NameNumberFits n -> NameNumberFits m ->
 eqb(W(Z.of_nat n))(W(Z.of_nat m))=Nat.eqb n m.
Proof.
 intros N M;unfold eqb;rewrite !U_W.
 rewrite(Z.mod_small(Z.of_nat n)wordModulus),
  (Z.mod_small(Z.of_nat m)wordModulus)
  by(split;[apply Nat2Z.is_nonneg|assumption]).
 destruct(Nat.eqb n m)eqn:Same.
 - apply Nat.eqb_eq in Same;subst m;apply Z.eqb_refl.
 - apply Nat.eqb_neq in Same;apply Z.eqb_neq;intro Equal.
   apply Same;apply Nat2Z.inj;exact Equal.
Qed.
Lemma bounded_number_key_equality a b : NumberKeyFits a -> NumberKeyFits b ->
 pairEq(nameNumWords a)(nameNumWords b)=nNumberKeyEq a b.
Proof.
 destruct a as[p n],b as[q m];intros N M.
 unfold pairEq,nameNumWords,nNumberKeyEq;cbn[fst snd].
 rewrite encoded_name_equality,(bounded_number_equality n m N M);reflexivity.
Qed.

Theorem number_entries_find_projection key xs :
 NumberKeyFits key -> NumberEntriesFit xs ->
 findEntry pairEq(nameNumWords key)
  (mapEntries(handle NameKind*nat)(word*word)(handle NameKind)nameNumWords xs)=
 findEntry nNumberKeyEq key xs.
Proof.
 intro Key;induction xs as[|[a h]rest IH];intro Fit;[reflexivity|].
 assert(A:NumberKeyFits a)by(apply(Fit a h);left;reflexivity).
 assert(Rest:NumberEntriesFit rest)by(intros k i Member;apply(Fit k i);right;exact Member).
 cbn[mapEntries map findEntry fst snd].
 rewrite(bounded_number_key_equality key a Key A).
 destruct(nNumberKeyEq key a);[reflexivity|exact(IH Rest)].
Qed.

Theorem number_entries_filter_projection key xs :
 NumberKeyFits key -> NumberEntriesFit xs ->
 mapEntries(handle NameKind*nat)(word*word)(handle NameKind)nameNumWords
  (filter(fun entry=>negb(nNumberKeyEq(fst entry)key))xs)=
 filter(fun entry=>negb(pairEq(fst entry)(nameNumWords key)))
  (mapEntries(handle NameKind*nat)(word*word)(handle NameKind)nameNumWords xs).
Proof.
 intro Key;induction xs as[|[a h]rest IH];intro Fit;[reflexivity|].
 assert(A:NumberKeyFits a)by(apply(Fit a h);left;reflexivity).
 assert(Rest:NumberEntriesFit rest)by(intros k i Member;apply(Fit k i);right;exact Member).
 cbn[mapEntries map filter fst snd].
 rewrite(bounded_number_key_equality a key A Key).
 destruct(nNumberKeyEq a key);cbn[negb filter map];
 [exact(IH Rest)|unfold mapEntries in IH;rewrite(IH Rest);reflexivity].
Qed.

Theorem number_entries_put_projection key h xs :
 NumberKeyFits key -> NumberEntriesFit xs ->
 mapEntries(handle NameKind*nat)(word*word)(handle NameKind)nameNumWords
  (putEntry nNumberKeyEq key h xs)=
 putEntry pairEq(nameNumWords key)h
  (mapEntries(handle NameKind*nat)(word*word)(handle NameKind)nameNumWords xs).
Proof.
 intros Key Fit;unfold putEntry.
 change((nameNumWords key,h)::
  mapEntries(handle NameKind*nat)(word*word)(handle NameKind)nameNumWords
   (filter(fun entry=>negb(nNumberKeyEq(fst entry)key))xs)=
  (nameNumWords key,h)::filter(fun entry=>negb(pairEq(fst entry)(nameNumWords key)))
   (mapEntries(handle NameKind*nat)(word*word)(handle NameKind)nameNumWords xs)).
 f_equal;apply number_entries_filter_projection;assumption.
Qed.

Theorem number_entries_fit_persistent hashes st rank :
 NWFAt hashes st rank -> NStoreNumbersFit st -> NumberEntriesFit(entries(nNums(nPers st))).
Proof.
 intros WF Fits[p n]h Member.
 destruct(find_entry_present(handle NameKind*nat)(handle NameKind)nNumberKeyEq(p,n)h
  (entries(nNums(nPers st)))n_number_key_eq_law Member)as[found Hit].
 change(nTableFind(nPers st)(NNumber p n)=Some found)in Hit.
 destruct(proj1(n_wf_cons_p hashes st rank WF(NNumber p n)found)Hit)as[View Tier].
 exact(n_store_number_fits st found p n Fits View).
Qed.
Theorem number_entries_fit_scratch hashes st rank :
 NWFAt hashes st rank -> NStoreNumbersFit st -> NumberEntriesFit(entries(nNums(nScr st))).
Proof.
 intros WF Fits[p n]h Member.
 destruct(find_entry_present(handle NameKind*nat)(handle NameKind)nNumberKeyEq(p,n)h
  (entries(nNums(nScr st)))n_number_key_eq_law Member)as[found Hit].
 change(nTableFind(nScr st)(NNumber p n)=Some found)in Hit.
 destruct(proj1(n_wf_cons_s hashes st rank WF(NNumber p n)found)Hit)as[View Tier].
 exact(n_store_number_fits st found p n Fits View).
Qed.

End AguaLArenaTypedNameNumberKeys.
Print Assumptions AguaLArenaTypedNameNumberKeys.number_entries_find_projection.
Print Assumptions AguaLArenaTypedNameNumberKeys.number_entries_filter_projection.
Print Assumptions AguaLArenaTypedNameNumberKeys.number_entries_put_projection.
Print Assumptions AguaLArenaTypedNameNumberKeys.number_entries_fit_persistent.
Print Assumptions AguaLArenaTypedNameNumberKeys.number_entries_fit_scratch.
