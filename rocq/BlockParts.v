(** Exact block records and syntactic recognition from
    Kernel/Inductives/BlockParts.lean and the capability/install spine from
    BlockInstall.lean. Recognition does not validate positivity or recursors.
    Level comparisons use the full fueled option comparator, preserving
    the upstream [isEquiv s zero == some true] test. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax LevelCompare.
Import ListNotations.
Unset Implicit Arguments.
Module InductiveBlocks.
Record MemberShape := mkMemberShape {
  ms_cvT : ConstantVal; ms_nIdx : nat; ms_ctors : list (ConstantVal * nat)
}.
Record RecShape := mkRecShape {
  rs_cvR : ConstantVal; rs_rP : nat; rs_mI : nat;
  rs_tgt : nat; rs_rhss : list Expr
}.
Record BlockShape := mkBlockShape {
  bs_members : list MemberShape; bs_recs : list RecShape;
  bs_nP : nat; bs_elim : Name; bs_resSort : Level;
  bs_large : bool; bs_isProp : bool
}.
Record BlockParts := mkBlockParts { toBlockShape : BlockShape }.
Definition defaultCV := mkConstantVal NAnon [] (ESort LZero).
Definition defaultMember := mkMemberShape defaultCV 0 [].
Definition defaultRec := mkRecShape defaultCV 0 0 0 [].
Fixpoint numCtorsOf (ms : list MemberShape) :=
  match ms with [] => 0 | m :: rest => length (ms_ctors m) + numCtorsOf rest end.
Definition blockK p := length (bs_members p).
Definition numCtors p := numCtorsOf (bs_members p).
Definition memberNames p := map (fun m => cv_name (ms_cvT m)) (bs_members p).
Definition nIdxs p := map ms_nIdx (bs_members p).
Definition blockLps p := match bs_members p with [] => [] | m :: _ => cv_lparams (ms_cvT m) end.
Definition allCtors p := concat (map ms_ctors (bs_members p)).
Definition recTgtAt p r := rs_tgt (nth r (bs_recs p) defaultRec).
Definition rulePrefixAt p r := rs_rP (nth r (bs_recs p) defaultRec).
Definition majorIdxAt p r := rs_mI (nth r (bs_recs p) defaultRec).
Definition levelIsProp s := match UniverseCompare.isEquiv s LZero with Some true => true | _ => false end.
Definition withSort p s := mkBlockShape (bs_members p) (bs_recs p) (bs_nP p)
  (bs_elim p) s (bs_large p) (levelIsProp s).
Definition complete (_ : BlockParts) p := mkBlockParts p.

Fixpoint stripPis (n : nat) (e : Expr) : option (list Expr * Expr) :=
  match n, e with
  | 0, _ => Some ([], e)
  | S k, EForall a b => option_map (fun q => (a :: fst q, snd q)) (stripPis k b)
  | _, _ => None
  end.
Fixpoint piBinders (e : Expr) : list Expr * Expr :=
  match e with EForall a b => let '(bs, body) := piBinders b in (a :: bs, body)
  | _ => ([],e) end.
Fixpoint mkPis (bs : list Expr) body :=
  match bs with [] => body | a :: rest => EForall a (mkPis rest body) end.
Lemma stripPis_rebuild : forall n e bs body,
  stripPis n e = Some (bs,body) -> length bs = n /\ mkPis bs body = e.
Proof.
  induction n as [|n IH]; intros e bs body h; simpl in h.
  - inversion h; auto.
  - destruct e; try discriminate.
    destruct (stripPis n e2) as [[ds z]|] eqn:he; simpl in h; try discriminate.
    pose proof (IH e2 ds z he) as [hl hr]. inversion h; subst. simpl; split; congruence.
Qed.
Lemma piBinders_rebuild : forall e, mkPis (fst (piBinders e)) (snd (piBinders e)) = e.
Proof.
  induction e; simpl; try reflexivity. destruct (piBinders e2); simpl in *; congruence.
Qed.
Fixpoint findNameIdx (names : list Name) (n : Name) : option nat :=
  match names with [] => None | x :: xs =>
    if Name_eqb x n then Some 0 else option_map S (findNameIdx xs n) end.
Fixpoint levelListEq (xs ys : list Level) : bool :=
  match xs,ys with [],[] => true | x::xs,y::ys => Level_eqb x y && levelListEq xs ys
  | _,_ => false end.
Definition memberIdxAt names lvls e :=
  match e with EConst n us => if levelListEq us lvls then findNameIdx names n else None
  | _ => None end.
Definition recTargetOf names mI ty :=
  match stripPis mI ty with
  | Some (_, EForall dom _) =>
    match getAppFn dom with EConst n _ => option_rect (fun _ => nat) (fun i => i) (length names) (findNameIdx names n)
    | _ => length names end
  | _ => length names end.
Definition RawCtor := (ConstantVal * (nat * nat))%type.
Definition RawRec := (ConstantVal * (nat * (nat * list RecRule)))%type.
Fixpoint blockSplitRecs (block : list ConstantInfo) : option (list RawRec) :=
  match block with [] => Some []
  | CIRec cv mi rp rules :: rest => option_map (cons (cv,(mi,(rp,rules)))) (blockSplitRecs rest)
  | _ => None end.
Fixpoint blockSplitCtors (block : list ConstantInfo) : option (list RawCtor * list RawRec) :=
  match block with
  | CICtor cv np nf :: rest => option_map (fun q => ((cv,(np,nf)) :: fst q, snd q)) (blockSplitCtors rest)
  | rest => option_map (fun rs => ([],rs)) (blockSplitRecs rest) end.
Fixpoint blockSplit (block : list ConstantInfo) : option (list ConstantVal * (list RawCtor * list RawRec)) :=
  match block with
  | CIInd cv _ :: rest => option_map (fun q => (cv :: fst q, snd q)) (blockSplit rest)
  | rest => option_map (fun q => ([],q)) (blockSplitCtors rest) end.
Definition blockCounts nPd k nC nR cvT (r : option (nat * nat)) :=
  match piBinders (cv_type cvT) with
  | (bs, ESort _) => if nPd <=? length bs then Some (nPd,length bs - nPd) else None
  | _ => match r with None => None | Some (mI,rP) =>
    if (rP <? nC + k) || (mI <? rP) then None
    else if rP - (nC + k) =? nPd then Some (nPd,mI-rP)
    else if (k <? nR) && (nPd+nR+nC <=? rP) then Some (nPd,mI-rP)
    else None end end.
Definition ctorMember names lps nP (c : ConstantVal * nat) :=
  match stripPis (nP + snd c) (cv_type (fst c)) with
  | Some (_,body) => memberIdxAt names (map LParam lps) (getAppFn body)
  | None => None end.
Definition optionNatEq (a b : option nat) :=
  match a,b with Some a,Some b => a =? b | None,None => true | _,_ => false end.
Definition blockGroups names lps nP k cs :=
  if k =? 1 then [cs] else map (fun m => filter (fun c => optionNatEq (ctorMember names lps nP c) (Some m)) cs) (seq 0 k).
Definition blockRecLpsOk p := forallb (fun r =>
  list_Name_eqb (cv_lparams (rs_cvR r)) (if bs_large p then bs_elim p :: blockLps p else blockLps p)) (bs_recs p).
Definition blockRecNameSetOk p :=
  let want := map (fun m => NStr (cv_name (ms_cvT m)) [114;101;99]) (bs_members p) in
  let got := map (fun r => cv_name (rs_cvR r)) (bs_recs p) in
  (length got =? length want) && forallb (fun n => Name_mem n got) want && forallb (fun n => Name_mem n want) got.
Definition litGuardNames := [natName;natZeroName;natSuccName;
  NStr NAnon [83;116;114;105;110;103];stringOfListName;listName;listNilName;listConsName;charName;charOfNatName].
Definition natOperationNames := map (NStr natName)
  [[112;114;101;100];[97;100;100];[115;117;98];[109;117;108];[112;111;119];[98;101;113];[98;108;101]].
Definition natPinnedNames := map (NStr natName)
  [[100;105;118];[109;111;100];[103;99;100];[108;97;110;100];[108;111;114];[120;111;114];
   [115;104;105;102;116;76;101;102;116];[115;104;105;102;116;82;105;103;104;116]].
Definition reservedRecName n := Name_mem n reservedBasisNames || Name_mem n litGuardNames ||
  Name_mem n natOperationNames || Name_mem n natPinnedNames.
Definition blockRecNamesUnreserved p := forallb (fun r => negb (reservedRecName (cv_name (rs_cvR r)))) (bs_recs p).
Fixpoint blockMemberCounts nPd k nC names (rs : list RawRec) m ts : option (list nat) :=
  match ts with [] => Some [] | cvT::rest =>
    let r := option_map (fun q : RawRec => (fst (snd q), fst (snd (snd q))))
      (find (fun q : RawRec => recTargetOf names (fst (snd q)) (cv_type (fst q)) =? m) rs) in
    match blockCounts nPd k nC (length rs) cvT r with
    | None => None | Some c => option_map (cons (snd c)) (blockMemberCounts nPd k nC names rs (S m) rest) end end.
Definition blockShape nPd block : option BlockShape :=
  match blockSplit block with
  | Some ((cvT0 :: ts) as cvTs,(cs,((cvR0,_) :: _) as rs)) =>
    let lps := cv_lparams cvT0 in let names := map cv_name cvTs in let k := length cvTs in
    match blockMemberCounts nPd k (length cs) names rs 0 cvTs with
    | None => None | Some ns =>
      if forallb (fun c => negb (Name_mem (cv_name c) reservedBasisNames)) cvTs &&
         forallb (fun r => negb (Name_mem (cv_name (fst r)) reservedBasisNames)) rs &&
         forallb (fun c => list_Name_eqb (cv_lparams c) lps) cvTs &&
         forallb (fun c => (fst (snd c) =? nPd) && list_Name_eqb (cv_lparams (fst c)) lps &&
           negb (Name_mem (cv_name (fst c)) reservedBasisNames)) cs then
        let s := match stripPis (nPd + hd 0 ns) (cv_type cvT0) with Some (_,ESort s) => s | _ => LZero end in
        let groups := blockGroups names lps nPd k (map (fun c => (fst c,snd (snd c))) cs) in
        let members := map (fun a => mkMemberShape (fst (fst a)) (snd (fst a)) (snd a)) (combine (combine cvTs ns) groups) in
        let recs := map (fun r => mkRecShape (fst r) (fst (snd (snd r))) (fst (snd r))
          (recTargetOf names (fst (snd r)) (cv_type (fst r))) (map rr_rhs (snd (snd (snd r))))) rs in
        let large := match cv_lparams cvR0 with elim::relps =>
          if list_Name_eqb relps lps && negb (Name_mem elim lps) then Some elim else None | [] => None end in
        Some (mkBlockShape members recs nPd (match large with Some n => n | None => NAnon end)
          s (match large with Some _ => true | None => false end) (levelIsProp s))
      else None end
  | _ => None end.
Definition blockParts nPd block := option_map mkBlockParts (blockShape nPd block).

Fixpoint mentionsAnyConst names e :=
  match e with
  | EConst n _ => Name_mem n names | EFVar _ ty => mentionsAnyConst names ty
  | EApp a b | ELam a b | EForall a b => mentionsAnyConst names a || mentionsAnyConst names b
  | ELet ty v b => mentionsAnyConst names ty || mentionsAnyConst names v || mentionsAnyConst names b
  | EProj s _ e => Name_mem s names || mentionsAnyConst names e
  | _ => false end.
Fixpoint piDomsMentionAny names e :=
  match e with EForall ty b => mentionsAnyConst names ty || piDomsMentionAny names b | _ => false end.
Definition blockRawRec p := existsb (fun ms => existsb (fun c => piDomsMentionAny (memberNames p) (cv_type (fst c))) (ms_ctors ms)) (bs_members p).
Fixpoint zeronessOf s : option (list Name) :=
  match s with LZero => Some [] | LSucc _ => None | LParam n => Some [n]
  | LMax a b => match zeronessOf a,zeronessOf b with Some ps,Some qs => Some (ps++qs) | _,_ => None end
  | LIMax _ b => zeronessOf b end.
Definition blockCapsAt p mi isRec :=
  let ms := nth mi (bs_members p) defaultMember in
  match ms_ctors ms with
  | [c] => mkIndCapsAll
      ((ms_nIdx ms =? 0) && negb (bs_isProp p) && negb isRec)
      (cv_name (fst c)) (bs_nP p) (snd c)
      ((ms_nIdx ms =? 0) && (snd c =? 0) && negb isRec) (bs_nP p)
      ((blockK p =? 1) && (snd c =? 0) && bs_isProp p)
      (zeronessOf (bs_resSort p)) (memberNames p) (bs_nP p) [cv_name (fst c)]
  | cs => mkIndCapsAll false NAnon 0 0 false 0 false
      (zeronessOf (bs_resSort p)) (memberNames p) (bs_nP p) (map (fun c => cv_name (fst c)) cs)
  end.
Fixpoint consBlockInds p isRec cvs i env :=
  match cvs with [] => env | cv::rest => consBlockInds p isRec rest (S i)
    (mkEnv (CIInd cv (blockCapsAt p i isRec) :: env_consts env) (env_tables env)) end.
Fixpoint consSumCtors nP ctors env :=
  match ctors with [] => env | (cv,nF)::rest => consSumCtors nP rest
    (mkEnv (CICtor cv nP nF :: env_consts env) (env_tables env)) end.
Fixpoint consBlockCtors nP ctors env :=
  match ctors with [] => env | cs::rest => consBlockCtors nP rest (consSumCtors nP cs env) end.
Fixpoint consBlockRecsBare p m (rs : list (ConstantVal * nat)) env :=
  match rs with [] => env | (cv,_)::rest => consBlockRecsBare p (S m) rest
    (mkEnv (CIRec cv (majorIdxAt p m) (rulePrefixAt p m) [] :: env_consts env) (env_tables env)) end.
Lemma consBlockInds_tables : forall p r cvs i env,
  env_tables (consBlockInds p r cvs i env) = env_tables env.
Proof. intros p r cvs; induction cvs as [|cv cvs IH]; intros; simpl; [reflexivity|rewrite IH; reflexivity]. Qed.
Lemma consSumCtors_tables : forall np cs env, env_tables (consSumCtors np cs env) = env_tables env.
Proof. intros np cs; induction cs as [|[cv nf] cs IH]; intros; simpl; [reflexivity|rewrite IH; reflexivity]. Qed.
Lemma consBlockCtors_tables : forall np cs env, env_tables (consBlockCtors np cs env) = env_tables env.
Proof. intros np cs; induction cs as [|c cs IH]; intros; simpl; [reflexivity|rewrite IH,consSumCtors_tables; reflexivity]. Qed.
Lemma consBlockRecsBare_tables : forall p m rs env,
  env_tables (consBlockRecsBare p m rs env) = env_tables env.
Proof. intros p m rs; revert m; induction rs as [|[cv nf] rs IH]; intros; simpl; [reflexivity|rewrite IH; reflexivity]. Qed.
Lemma findNameIdx_sound : forall names n i,
  findNameIdx names n = Some i -> nth_error names i = Some n.
Proof.
  induction names as [|x xs IH]; intros n i h; simpl in h; try discriminate.
  destruct (Name_eqb x n) eqn:he.
  - apply Name_eqb_eq in he; subst. inversion h; reflexivity.
  - destruct (findNameIdx xs n) eqn:hi; simpl in h; try discriminate.
    inversion h; subst. simpl; apply IH; exact hi.
Qed.
Lemma blockMemberCounts_length : forall np k nc names rs m ts ns,
  blockMemberCounts np k nc names rs m ts = Some ns -> length ns = length ts.
Proof.
  intros np k nc names rs m ts; revert m; induction ts as [|cv ts IH]; intros m ns h; simpl in h.
  - inversion h; reflexivity.
  - destruct (blockCounts np k nc (length rs) cv
       (option_map (fun q : RawRec => (fst (snd q),fst (snd (snd q))))
       (find (fun q : RawRec => recTargetOf names (fst (snd q)) (cv_type (fst q)) =? m) rs))) as [[a b]|] eqn:hc; try discriminate.
    destruct (blockMemberCounts np k nc names rs (S m) ts) as [rest|] eqn:hr; simpl in h; try discriminate.
    inversion h; subst. simpl. f_equal. apply (IH (S m)); exact hr.
Qed.
Lemma blockGroups_length : forall names lps np k cs,
  length (blockGroups names lps np k cs) = k.
Proof.
  intros; unfold blockGroups. destruct (k =? 1) eqn:hk.
  - apply Nat.eqb_eq in hk; subst; reflexivity.
  - rewrite length_map,length_seq; reflexivity.
Qed.
Lemma blockGroups_member : forall names lps np k cs m group c,
  k <> 1 -> nth_error (blockGroups names lps np k cs) m = Some group ->
  In c group -> In c cs /\ ctorMember names lps np c = Some m.
Proof.
  intros names lps np k cs m group c hk hg hc; unfold blockGroups in hg.
  destruct (k =? 1) eqn:he; [apply Nat.eqb_eq in he; contradiction|].
  rewrite nth_error_map in hg.
  destruct (nth_error (seq 0 k) m) eqn:hm; simpl in hg; try discriminate.
  assert (hn : n = m).
  { rewrite nth_error_seq in hm. destruct (m <? k); inversion hm; reflexivity. }
  subst n. inversion hg; subst group. apply filter_In in hc as [hc ht]. split; [exact hc|].
  unfold optionNatEq in ht. destruct (ctorMember names lps np c); try discriminate.
  apply Nat.eqb_eq in ht; subst; reflexivity.
Qed.
End InductiveBlocks.
Print Assumptions InductiveBlocks.stripPis_rebuild.
