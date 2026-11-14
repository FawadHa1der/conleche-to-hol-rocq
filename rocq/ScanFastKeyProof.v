(** Exact known- and unknown-key correspondence for the direct byte switch. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanFastKey.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module ScanFastKeyProof.
Definition slice(b:Bytes)(i kl:nat):Bytes:=firstn kl(skipn(i+1)b).
Lemma slice_length:forall b i kl,i+1+kl<=length b->length(slice b i kl)=kl.
Proof. intros;unfold slice;rewrite length_firstn,length_skipn;lia. Qed.
Lemma slice_nth:forall b i kl n,n<kl->nth n(slice b i kl)0=ScanCursor.byteAt b(i+1+n).
Proof.
 intros b i kl n bound;unfold slice.
 assert(test:(n<?kl)=true)by(apply Nat.ltb_lt;assumption).
 rewrite nth_firstn,test,nth_skipn;reflexivity.
Qed.
Lemma slice_exact:forall b i spelling,i+1+length spelling<=length b->
 (forall n,n<length spelling->ScanCursor.byteAt b(i+1+n)=nth n spelling 0)->
 slice b i(length spelling)=spelling.
Proof.
 intros b i spelling bound reads;apply nth_ext with(d:=0)(d':=0).
 - apply slice_length;assumption.
 - intros n inside;rewrite slice_length in inside by assumption.
   rewrite slice_nth by assumption;apply reads;assumption.
Qed.
Ltac spelling_of k := lazymatch k with
 | kAll => constr:([97;108;108])
 | kApp => constr:([97;112;112])
 | kArg => constr:([97;114;103])
 | kAxiom => constr:([97;120;105;111;109])
 | kBinderInfo => constr:([98;105;110;100;101;114;73;110;102;111])
 | kBody => constr:([98;111;100;121])
 | kBvar => constr:([98;118;97;114])
 | kCidx => constr:([99;105;100;120])
 | kConst => constr:([99;111;110;115;116])
 | kCtor => constr:([99;116;111;114])
 | kCtors => constr:([99;116;111;114;115])
 | kDef => constr:([100;101;102])
 | kFn => constr:([102;110])
 | kForallE => constr:([102;111;114;97;108;108;69])
 | kHints => constr:([104;105;110;116;115])
 | kI => constr:([105])
 | kIdx => constr:([105;100;120])
 | kIe => constr:([105;101])
 | kIl => constr:([105;108])
 | kImax => constr:([105;109;97;120])
 | kIn => constr:([105;110])
 | kInduct => constr:([105;110;100;117;99;116])
 | kInductive => constr:([105;110;100;117;99;116;105;118;101])
 | kIsRec => constr:([105;115;82;101;99])
 | kIsReflexive => constr:([105;115;82;101;102;108;101;120;105;118;101])
 | kIsUnsafe => constr:([105;115;85;110;115;97;102;101])
 | kK => constr:([107])
 | kKind => constr:([107;105;110;100])
 | kLam => constr:([108;97;109])
 | kLetE => constr:([108;101;116;69])
 | kLevelParams => constr:([108;101;118;101;108;80;97;114;97;109;115])
 | kMax => constr:([109;97;120])
 | kMeta => constr:([109;101;116;97])
 | kName => constr:([110;97;109;101])
 | kNatVal => constr:([110;97;116;86;97;108])
 | kNfields => constr:([110;102;105;101;108;100;115])
 | kNondep => constr:([110;111;110;100;101;112])
 | kNum => constr:([110;117;109])
 | kNumFields => constr:([110;117;109;70;105;101;108;100;115])
 | kNumIndices => constr:([110;117;109;73;110;100;105;99;101;115])
 | kNumMinors => constr:([110;117;109;77;105;110;111;114;115])
 | kNumMotives => constr:([110;117;109;77;111;116;105;118;101;115])
 | kNumNested => constr:([110;117;109;78;101;115;116;101;100])
 | kNumParams => constr:([110;117;109;80;97;114;97;109;115])
 | kOpaque => constr:([111;112;97;113;117;101])
 | kParam => constr:([112;97;114;97;109])
 | kPre => constr:([112;114;101])
 | kProj => constr:([112;114;111;106])
 | kQuot => constr:([113;117;111;116])
 | kRecs => constr:([114;101;99;115])
 | kRegular => constr:([114;101;103;117;108;97;114])
 | kRhs => constr:([114;104;115])
 | kRules => constr:([114;117;108;101;115])
 | kSafety => constr:([115;97;102;101;116;121])
 | kSort => constr:([115;111;114;116])
 | kStr => constr:([115;116;114])
 | kStrVal => constr:([115;116;114;86;97;108])
 | kStruct => constr:([115;116;114;117;99;116])
 | kSucc => constr:([115;117;99;99])
 | kThm => constr:([116;104;109])
 | kType => constr:([116;121;112;101])
 | kTypeName => constr:([116;121;112;101;78;97;109;101])
 | kTypes => constr:([116;121;112;101;115])
 | kUs => constr:([117;115])
 | kValue => constr:([118;97;108;117;101])
 end.
Ltac split_literals :=
 repeat match goal with
 |h: andb _ _=true|-_ => apply andb_true_iff in h;destruct h
 |h: Nat.eqb _ _=true|-_ => apply Nat.eqb_eq in h
 end.
Ltac table_member := lazymatch goal with
 | |-In(_,kAll)Scan.keyTable => unfold Scan.keyTable;do 0 right;left;reflexivity
 | |-In(_,kApp)Scan.keyTable => unfold Scan.keyTable;do 1 right;left;reflexivity
 | |-In(_,kArg)Scan.keyTable => unfold Scan.keyTable;do 2 right;left;reflexivity
 | |-In(_,kAxiom)Scan.keyTable => unfold Scan.keyTable;do 3 right;left;reflexivity
 | |-In(_,kBinderInfo)Scan.keyTable => unfold Scan.keyTable;do 4 right;left;reflexivity
 | |-In(_,kBody)Scan.keyTable => unfold Scan.keyTable;do 5 right;left;reflexivity
 | |-In(_,kBvar)Scan.keyTable => unfold Scan.keyTable;do 6 right;left;reflexivity
 | |-In(_,kCidx)Scan.keyTable => unfold Scan.keyTable;do 7 right;left;reflexivity
 | |-In(_,kConst)Scan.keyTable => unfold Scan.keyTable;do 8 right;left;reflexivity
 | |-In(_,kCtor)Scan.keyTable => unfold Scan.keyTable;do 9 right;left;reflexivity
 | |-In(_,kCtors)Scan.keyTable => unfold Scan.keyTable;do 10 right;left;reflexivity
 | |-In(_,kDef)Scan.keyTable => unfold Scan.keyTable;do 11 right;left;reflexivity
 | |-In(_,kFn)Scan.keyTable => unfold Scan.keyTable;do 12 right;left;reflexivity
 | |-In(_,kForallE)Scan.keyTable => unfold Scan.keyTable;do 13 right;left;reflexivity
 | |-In(_,kHints)Scan.keyTable => unfold Scan.keyTable;do 14 right;left;reflexivity
 | |-In(_,kI)Scan.keyTable => unfold Scan.keyTable;do 15 right;left;reflexivity
 | |-In(_,kIdx)Scan.keyTable => unfold Scan.keyTable;do 16 right;left;reflexivity
 | |-In(_,kIe)Scan.keyTable => unfold Scan.keyTable;do 17 right;left;reflexivity
 | |-In(_,kIl)Scan.keyTable => unfold Scan.keyTable;do 18 right;left;reflexivity
 | |-In(_,kImax)Scan.keyTable => unfold Scan.keyTable;do 19 right;left;reflexivity
 | |-In(_,kIn)Scan.keyTable => unfold Scan.keyTable;do 20 right;left;reflexivity
 | |-In(_,kInduct)Scan.keyTable => unfold Scan.keyTable;do 21 right;left;reflexivity
 | |-In(_,kInductive)Scan.keyTable => unfold Scan.keyTable;do 22 right;left;reflexivity
 | |-In(_,kIsRec)Scan.keyTable => unfold Scan.keyTable;do 23 right;left;reflexivity
 | |-In(_,kIsReflexive)Scan.keyTable => unfold Scan.keyTable;do 24 right;left;reflexivity
 | |-In(_,kIsUnsafe)Scan.keyTable => unfold Scan.keyTable;do 25 right;left;reflexivity
 | |-In(_,kK)Scan.keyTable => unfold Scan.keyTable;do 26 right;left;reflexivity
 | |-In(_,kKind)Scan.keyTable => unfold Scan.keyTable;do 27 right;left;reflexivity
 | |-In(_,kLam)Scan.keyTable => unfold Scan.keyTable;do 28 right;left;reflexivity
 | |-In(_,kLetE)Scan.keyTable => unfold Scan.keyTable;do 29 right;left;reflexivity
 | |-In(_,kLevelParams)Scan.keyTable => unfold Scan.keyTable;do 30 right;left;reflexivity
 | |-In(_,kMax)Scan.keyTable => unfold Scan.keyTable;do 31 right;left;reflexivity
 | |-In(_,kMeta)Scan.keyTable => unfold Scan.keyTable;do 32 right;left;reflexivity
 | |-In(_,kName)Scan.keyTable => unfold Scan.keyTable;do 33 right;left;reflexivity
 | |-In(_,kNatVal)Scan.keyTable => unfold Scan.keyTable;do 34 right;left;reflexivity
 | |-In(_,kNfields)Scan.keyTable => unfold Scan.keyTable;do 35 right;left;reflexivity
 | |-In(_,kNondep)Scan.keyTable => unfold Scan.keyTable;do 36 right;left;reflexivity
 | |-In(_,kNum)Scan.keyTable => unfold Scan.keyTable;do 37 right;left;reflexivity
 | |-In(_,kNumFields)Scan.keyTable => unfold Scan.keyTable;do 38 right;left;reflexivity
 | |-In(_,kNumIndices)Scan.keyTable => unfold Scan.keyTable;do 39 right;left;reflexivity
 | |-In(_,kNumMinors)Scan.keyTable => unfold Scan.keyTable;do 40 right;left;reflexivity
 | |-In(_,kNumMotives)Scan.keyTable => unfold Scan.keyTable;do 41 right;left;reflexivity
 | |-In(_,kNumNested)Scan.keyTable => unfold Scan.keyTable;do 42 right;left;reflexivity
 | |-In(_,kNumParams)Scan.keyTable => unfold Scan.keyTable;do 43 right;left;reflexivity
 | |-In(_,kOpaque)Scan.keyTable => unfold Scan.keyTable;do 44 right;left;reflexivity
 | |-In(_,kParam)Scan.keyTable => unfold Scan.keyTable;do 45 right;left;reflexivity
 | |-In(_,kPre)Scan.keyTable => unfold Scan.keyTable;do 46 right;left;reflexivity
 | |-In(_,kProj)Scan.keyTable => unfold Scan.keyTable;do 47 right;left;reflexivity
 | |-In(_,kQuot)Scan.keyTable => unfold Scan.keyTable;do 48 right;left;reflexivity
 | |-In(_,kRecs)Scan.keyTable => unfold Scan.keyTable;do 49 right;left;reflexivity
 | |-In(_,kRegular)Scan.keyTable => unfold Scan.keyTable;do 50 right;left;reflexivity
 | |-In(_,kRhs)Scan.keyTable => unfold Scan.keyTable;do 51 right;left;reflexivity
 | |-In(_,kRules)Scan.keyTable => unfold Scan.keyTable;do 52 right;left;reflexivity
 | |-In(_,kSafety)Scan.keyTable => unfold Scan.keyTable;do 53 right;left;reflexivity
 | |-In(_,kSort)Scan.keyTable => unfold Scan.keyTable;do 54 right;left;reflexivity
 | |-In(_,kStr)Scan.keyTable => unfold Scan.keyTable;do 55 right;left;reflexivity
 | |-In(_,kStrVal)Scan.keyTable => unfold Scan.keyTable;do 56 right;left;reflexivity
 | |-In(_,kStruct)Scan.keyTable => unfold Scan.keyTable;do 57 right;left;reflexivity
 | |-In(_,kSucc)Scan.keyTable => unfold Scan.keyTable;do 58 right;left;reflexivity
 | |-In(_,kThm)Scan.keyTable => unfold Scan.keyTable;do 59 right;left;reflexivity
 | |-In(_,kType)Scan.keyTable => unfold Scan.keyTable;do 60 right;left;reflexivity
 | |-In(_,kTypeName)Scan.keyTable => unfold Scan.keyTable;do 61 right;left;reflexivity
 | |-In(_,kTypes)Scan.keyTable => unfold Scan.keyTable;do 62 right;left;reflexivity
 | |-In(_,kUs)Scan.keyTable => unfold Scan.keyTable;do 63 right;left;reflexivity
 | |-In(_,kValue)Scan.keyTable => unfold Scan.keyTable;do 64 right;left;reflexivity
 end.
Ltac byte_read :=
 match goal with h:ScanCursor.byteAt ?b ?x = ?v|-ScanCursor.byteAt ?b ?y = ?v=>
   replace y with x by lia;exact h end.
Ltac byte_offsets offset :=
 first[lia|destruct offset as[|offset];[cbn[nth];byte_read|byte_offsets offset]].
Ltac solve_known :=
 lazymatch goal with |- In(slice ?b ?i ?kl,?k) Scan.keyTable =>
 let spelling:=spelling_of k in
 assert(exact_slice:slice b i kl=spelling)by(
   match goal with h:kl = ?n|-_=>subst kl end;
   change(slice b i(length spelling)=spelling);
   apply slice_exact;[cbn[length];lia|];
   intros offset bound;cbn[length]in bound;byte_offsets offset);
 rewrite exact_slice;table_member
 end.
Ltac solve_branch :=
 cbn beta iota zeta;
 repeat match goal with |-context[if ?test then _ else _]=>destruct test eqn:? end;
 try(left;reflexivity);
 right;
 unfold ScanFastKey.lit1,ScanFastKey.lit2,ScanFastKey.lit3,ScanFastKey.lit4,
   ScanFastKey.lit5,ScanFastKey.lit6,ScanFastKey.lit7,ScanFastKey.lit8,
   ScanFastKey.lit9,ScanFastKey.lit10 in *;
 split_literals;solve_known.
Lemma keyAt_97:forall b i kl,i+1+kl<=length b->ScanCursor.byteAt b(i+1)=97->
 ScanFastKey.keyAt b i kl=kUnknown\/
 In(slice b i kl,ScanFastKey.keyAt b i kl)Scan.keyTable.
Proof.
 intros b i kl bounds head_value;unfold ScanFastKey.keyAt;rewrite head_value;solve_branch.
Qed.
Lemma keyAt_98:forall b i kl,i+1+kl<=length b->ScanCursor.byteAt b(i+1)=98->
 ScanFastKey.keyAt b i kl=kUnknown\/
 In(slice b i kl,ScanFastKey.keyAt b i kl)Scan.keyTable.
Proof.
 intros b i kl bounds head_value;unfold ScanFastKey.keyAt;rewrite head_value;solve_branch.
Qed.
Lemma keyAt_99:forall b i kl,i+1+kl<=length b->ScanCursor.byteAt b(i+1)=99->
 ScanFastKey.keyAt b i kl=kUnknown\/
 In(slice b i kl,ScanFastKey.keyAt b i kl)Scan.keyTable.
Proof.
 intros b i kl bounds head_value;unfold ScanFastKey.keyAt;rewrite head_value;solve_branch.
Qed.
Lemma keyAt_100:forall b i kl,i+1+kl<=length b->ScanCursor.byteAt b(i+1)=100->
 ScanFastKey.keyAt b i kl=kUnknown\/
 In(slice b i kl,ScanFastKey.keyAt b i kl)Scan.keyTable.
Proof.
 intros b i kl bounds head_value;unfold ScanFastKey.keyAt;rewrite head_value;solve_branch.
Qed.
Lemma keyAt_102:forall b i kl,i+1+kl<=length b->ScanCursor.byteAt b(i+1)=102->
 ScanFastKey.keyAt b i kl=kUnknown\/
 In(slice b i kl,ScanFastKey.keyAt b i kl)Scan.keyTable.
Proof.
 intros b i kl bounds head_value;unfold ScanFastKey.keyAt;rewrite head_value;solve_branch.
Qed.
Lemma keyAt_104:forall b i kl,i+1+kl<=length b->ScanCursor.byteAt b(i+1)=104->
 ScanFastKey.keyAt b i kl=kUnknown\/
 In(slice b i kl,ScanFastKey.keyAt b i kl)Scan.keyTable.
Proof.
 intros b i kl bounds head_value;unfold ScanFastKey.keyAt;rewrite head_value;solve_branch.
Qed.
Lemma keyAt_105:forall b i kl,i+1+kl<=length b->ScanCursor.byteAt b(i+1)=105->
 ScanFastKey.keyAt b i kl=kUnknown\/
 In(slice b i kl,ScanFastKey.keyAt b i kl)Scan.keyTable.
Proof.
 intros b i kl bounds head_value;unfold ScanFastKey.keyAt;rewrite head_value;solve_branch.
Qed.
Lemma keyAt_107:forall b i kl,i+1+kl<=length b->ScanCursor.byteAt b(i+1)=107->
 ScanFastKey.keyAt b i kl=kUnknown\/
 In(slice b i kl,ScanFastKey.keyAt b i kl)Scan.keyTable.
Proof.
 intros b i kl bounds head_value;unfold ScanFastKey.keyAt;rewrite head_value;solve_branch.
Qed.
Lemma keyAt_108:forall b i kl,i+1+kl<=length b->ScanCursor.byteAt b(i+1)=108->
 ScanFastKey.keyAt b i kl=kUnknown\/
 In(slice b i kl,ScanFastKey.keyAt b i kl)Scan.keyTable.
Proof.
 intros b i kl bounds head_value;unfold ScanFastKey.keyAt;rewrite head_value;solve_branch.
Qed.
Lemma keyAt_109:forall b i kl,i+1+kl<=length b->ScanCursor.byteAt b(i+1)=109->
 ScanFastKey.keyAt b i kl=kUnknown\/
 In(slice b i kl,ScanFastKey.keyAt b i kl)Scan.keyTable.
Proof.
 intros b i kl bounds head_value;unfold ScanFastKey.keyAt;rewrite head_value;solve_branch.
Qed.
Lemma keyAt_110:forall b i kl,i+1+kl<=length b->ScanCursor.byteAt b(i+1)=110->
 ScanFastKey.keyAt b i kl=kUnknown\/
 In(slice b i kl,ScanFastKey.keyAt b i kl)Scan.keyTable.
Proof.
 intros b i kl bounds head_value;unfold ScanFastKey.keyAt;rewrite head_value;solve_branch.
Qed.
Lemma keyAt_111:forall b i kl,i+1+kl<=length b->ScanCursor.byteAt b(i+1)=111->
 ScanFastKey.keyAt b i kl=kUnknown\/
 In(slice b i kl,ScanFastKey.keyAt b i kl)Scan.keyTable.
Proof.
 intros b i kl bounds head_value;unfold ScanFastKey.keyAt;rewrite head_value;solve_branch.
Qed.
Lemma keyAt_112:forall b i kl,i+1+kl<=length b->ScanCursor.byteAt b(i+1)=112->
 ScanFastKey.keyAt b i kl=kUnknown\/
 In(slice b i kl,ScanFastKey.keyAt b i kl)Scan.keyTable.
Proof.
 intros b i kl bounds head_value;unfold ScanFastKey.keyAt;rewrite head_value;solve_branch.
Qed.
Lemma keyAt_113:forall b i kl,i+1+kl<=length b->ScanCursor.byteAt b(i+1)=113->
 ScanFastKey.keyAt b i kl=kUnknown\/
 In(slice b i kl,ScanFastKey.keyAt b i kl)Scan.keyTable.
Proof.
 intros b i kl bounds head_value;unfold ScanFastKey.keyAt;rewrite head_value;solve_branch.
Qed.
Lemma keyAt_114:forall b i kl,i+1+kl<=length b->ScanCursor.byteAt b(i+1)=114->
 ScanFastKey.keyAt b i kl=kUnknown\/
 In(slice b i kl,ScanFastKey.keyAt b i kl)Scan.keyTable.
Proof.
 intros b i kl bounds head_value;unfold ScanFastKey.keyAt;rewrite head_value;solve_branch.
Qed.
Lemma keyAt_115:forall b i kl,i+1+kl<=length b->ScanCursor.byteAt b(i+1)=115->
 ScanFastKey.keyAt b i kl=kUnknown\/
 In(slice b i kl,ScanFastKey.keyAt b i kl)Scan.keyTable.
Proof.
 intros b i kl bounds head_value;unfold ScanFastKey.keyAt;rewrite head_value;solve_branch.
Qed.
Lemma keyAt_116:forall b i kl,i+1+kl<=length b->ScanCursor.byteAt b(i+1)=116->
 ScanFastKey.keyAt b i kl=kUnknown\/
 In(slice b i kl,ScanFastKey.keyAt b i kl)Scan.keyTable.
Proof.
 intros b i kl bounds head_value;unfold ScanFastKey.keyAt;rewrite head_value;solve_branch.
Qed.
Lemma keyAt_117:forall b i kl,i+1+kl<=length b->ScanCursor.byteAt b(i+1)=117->
 ScanFastKey.keyAt b i kl=kUnknown\/
 In(slice b i kl,ScanFastKey.keyAt b i kl)Scan.keyTable.
Proof.
 intros b i kl bounds head_value;unfold ScanFastKey.keyAt;rewrite head_value;solve_branch.
Qed.
Lemma keyAt_118:forall b i kl,i+1+kl<=length b->ScanCursor.byteAt b(i+1)=118->
 ScanFastKey.keyAt b i kl=kUnknown\/
 In(slice b i kl,ScanFastKey.keyAt b i kl)Scan.keyTable.
Proof.
 intros b i kl bounds head_value;unfold ScanFastKey.keyAt;rewrite head_value;solve_branch.
Qed.
Theorem keyAt_sound:forall b i kl,i+1+kl<=length b->
 ScanFastKey.keyAt b i kl=kUnknown\/
 In(slice b i kl,ScanFastKey.keyAt b i kl)Scan.keyTable.
Proof.
 intros b i kl bounds;
 remember(ScanCursor.byteAt b(i+1))as head eqn:head_value;
 symmetry in head_value.
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[apply keyAt_97;assumption|].
 destruct head as[|head];[apply keyAt_98;assumption|].
 destruct head as[|head];[apply keyAt_99;assumption|].
 destruct head as[|head];[apply keyAt_100;assumption|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[apply keyAt_102;assumption|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[apply keyAt_104;assumption|].
 destruct head as[|head];[apply keyAt_105;assumption|].
 destruct head as[|head];[left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity|].
 destruct head as[|head];[apply keyAt_107;assumption|].
 destruct head as[|head];[apply keyAt_108;assumption|].
 destruct head as[|head];[apply keyAt_109;assumption|].
 destruct head as[|head];[apply keyAt_110;assumption|].
 destruct head as[|head];[apply keyAt_111;assumption|].
 destruct head as[|head];[apply keyAt_112;assumption|].
 destruct head as[|head];[apply keyAt_113;assumption|].
 destruct head as[|head];[apply keyAt_114;assumption|].
 destruct head as[|head];[apply keyAt_115;assumption|].
 destruct head as[|head];[apply keyAt_116;assumption|].
 destruct head as[|head];[apply keyAt_117;assumption|].
 destruct head as[|head];[apply keyAt_118;assumption|].
 left;unfold ScanFastKey.keyAt;rewrite head_value;reflexivity.
Qed.
End ScanFastKeyProof.
Print Assumptions ScanFastKeyProof.keyAt_sound.
