(** Direct list-byte recognizer for the pinned upstream lean4export dialect.
    Loop fuel is derived from input length and its irrelevance above that
    bound is proved below. It is not a user-selected parsing limit. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes.
Import ListNotations ScanTypes.
Set Implicit Arguments.
Module Scan.
Definition isWs c := Nat.eqb c 32 || Nat.eqb c 9 || Nat.eqb c 13.
Definition isDigit c := (48 <=? c) && (c <=? 57).
Fixpoint dropWhile {A} (p : A -> bool) (xs : list A) :=
  match xs with [] => [] | x :: rest => if p x then dropWhile p rest else xs end.
Fixpoint takeWhile {A} (p : A -> bool) (xs : list A) :=
  match xs with [] => [] | x :: rest => if p x then x :: takeWhile p rest else [] end.
Definition digitsVal ds := fold_left (fun acc d => acc * 10 + (d - 48)) ds 0.
Definition naiveNum (l : Bytes) : option (nat * Bytes) :=
  match takeWhile isDigit l with
  | [] => None
  | 48 :: (_ :: _) => None
  | ds => Some (digitsVal ds, dropWhile isDigit l)
  end.
Definition naiveNat l := match naiveNum l with
  | Some (n,r) => ok n r | None => err expectedNat l end.
Fixpoint stripBytes (prefix l : Bytes) : option Bytes :=
  match prefix, l with
  | [], _ => Some l
  | c :: p, d :: r => if Nat.eqb c d then stripBytes p r else None
  | _, _ => None
  end.
Definition naiveLit (s : string) l := stripBytes (bytes s) l.
Definition naiveBool l : NRes bool :=
  match naiveLit "true" l with Some r => ok true r | None =>
    match naiveLit "false" l with Some r => ok false r | None => err expectedBool l end end.
Fixpoint naiveStrBody (l : Bytes) : option (Bytes * Bytes) :=
  match l with
  | [] => None
  | 34 :: rest => Some ([],rest)
  | 92 :: d :: rest => if d <? 32 then None else
      match naiveStrBody rest with Some (b,r) => Some (92::d::b,r) | None => None end
  | 92 :: [] => None
  | c :: rest => if c <? 32 then None else
      match naiveStrBody rest with Some (b,r) => Some (c::b,r) | None => None end
  end.
Definition inRange lo hi c := (lo <=? c) && (c <=? hi).
Definition cont c := inRange 128 191 c.
Fixpoint decodeUTF8 (l : Bytes) : option (list nat) :=
  match l with
  | [] => Some []
  | a :: rest =>
    if a <? 128 then option_map (cons a) (decodeUTF8 rest) else
    if inRange 194 223 a then
      match rest with
      | b :: rest' => if cont b then option_map (cons ((a-192)*64+b-128)) (decodeUTF8 rest') else None
      | _ => None end
    else if inRange 224 239 a then
      match rest with
      | b :: c :: rest' =>
        if (if Nat.eqb a 224 then inRange 160 191 b else
            if Nat.eqb a 237 then inRange 128 159 b else cont b) && cont c then
          option_map (cons ((a-224)*4096+(b-128)*64+c-128)) (decodeUTF8 rest') else None
      | _ => None end
    else if inRange 240 244 a then
      match rest with
      | b :: c :: d :: rest' =>
        if (if Nat.eqb a 240 then inRange 144 191 b else
            if Nat.eqb a 244 then inRange 128 143 b else cont b) && cont c && cont d then
          option_map (cons ((a-240)*262144+(b-128)*4096+(c-128)*64+d-128)) (decodeUTF8 rest') else None
      | _ => None end
    else None
  end.
Definition validUTF8 l := match decodeUTF8 l with Some _ => true | None => false end.
Definition utf8Of n : Bytes :=
  if n <? 128 then [n] else if n <? 2048 then [192+n/64;128+n mod 64]
  else if n <? 65536 then [224+n/4096;128+(n/64) mod 64;128+n mod 64]
  else [240+n/262144;128+(n/4096) mod 64;128+(n/64) mod 64;128+n mod 64].
Definition hexVal c : option nat :=
  if inRange 48 57 c then Some (c-48) else
  if inRange 65 70 c then Some (c-55) else
  if inRange 97 102 c then Some (c-87) else None.
Definition hex4 a b c d :=
  match hexVal a,hexVal b,hexVal c,hexVal d with
  | Some a,Some b,Some c,Some d => Some (a*4096+b*256+c*16+d)
  | _,_,_,_ => None end.
Definition simpleEscape c : option nat :=
  match c with 34 => Some 34 | 92 => Some 92 | 47 => Some 47
    | 98 => Some 8 | 102 => Some 12 | 110 => Some 10 | 114 => Some 13 | 116 => Some 9
    | _ => None end.
Fixpoint unescape (l : Bytes) : option Bytes :=
  match l with
  | [] => Some []
  | 92 :: d :: rest =>
    match simpleEscape d with
    | Some c => option_map (cons c) (unescape rest)
    | None =>
      if Nat.eqb d 117 then match rest with
      | a :: b :: c :: d :: r =>
        match hex4 a b c d with
        | None => None
        | Some v =>
          if (v <? 55296) || (57344 <=? v) then option_map (app (utf8Of v)) (unescape r)
          else if 56320 <=? v then option_map (app (utf8Of 65533)) (unescape r)
          else match r with
          | 92 :: 117 :: a' :: b' :: c' :: d' :: r' =>
            if Nat.eqb a' 100 || Nat.eqb a' 68 then
              match hex4 a' b' c' d' with
              | Some w => if 56320 <=? w then
                  option_map (app (utf8Of ((v mod 1024)*1024+(w mod 1024)+65536))) (unescape r')
                else option_map (app (utf8Of 65533)) (unescape r)
              | None => option_map (app (utf8Of 65533)) (unescape r)
              end
            else option_map (app (utf8Of 65533)) (unescape r)
          | _ => option_map (app (utf8Of 65533)) (unescape r)
          end
        end
      | _ => None end else None
    end
  | 92 :: [] => None
  | c :: rest => option_map (cons c) (unescape rest)
  end.
Definition naiveStr l : NRes Bytes :=
  match l with
  | 34 :: l' =>
    match naiveStrBody l' with
    | None => err expectedString l
    | Some (body,rest) =>
      if existsb (Nat.eqb 92) body then
        match unescape body with
        | Some s => if validUTF8 s then ok s rest else err badEscape l
        | None => err badEscape l end
      else if validUTF8 body then ok body rest else err badUtf8 l
    end
  | _ => err expectedString l
  end.
Definition naiveQuotedNat l : NRes nat :=
  match l with
  | 34 :: l' =>
    match takeWhile isDigit l', dropWhile isDigit l' with
    | [], _ => err badNatVal l
    | ds, 34 :: rest => ok (digitsVal ds) rest
    | _, _ => err badNatVal l end
  | _ => err badNatVal l end.
Definition naiveBinderInfo l : NRes unit :=
  match l with
  | 34 :: l' =>
    match naiveLit "default""" l' with Some r => ok tt r | None =>
    match naiveLit "implicit""" l' with Some r => ok tt r | None =>
    match naiveLit "strictImplicit""" l' with Some r => ok tt r | None =>
    match naiveLit "instImplicit""" l' with Some r => ok tt r | None => err badBinderInfo l end end end end
  | _ => err badBinderInfo l end.
Fixpoint naiveKeyBody l : option (Bytes * Bytes) :=
  match l with
  | [] => None
  | 34 :: rest => Some ([],rest)
  | c :: rest => if (c <? 32) || Nat.eqb c 92 then None else
    match naiveKeyBody rest with Some (key,r) => Some (c::key,r) | None => None end
  end.
Fixpoint bytesEq (a b : Bytes) :=
  match a,b with [],[] => true | x::xs,y::ys => Nat.eqb x y && bytesEq xs ys | _,_ => false end.

(** Every loop step either returns, or consumes a strict suffix. *)
Inductive LoopStep (State A : Type) := Finished (r : NRes A) | Continue (rest : Bytes) (state : State).
Arguments Finished {State A} _.
Arguments Continue {State A} _ _.
Fixpoint runLoop {State A} (step : Bytes -> State -> LoopStep State A) (fuel : nat) (l : Bytes) (st : State) : NRes A :=
  match fuel with
  | 0 => err noProgress l
  | S fuel' => match step l st with
      | Finished r => r
      | Continue rest st' => if List.length rest <? List.length l then runLoop step fuel' rest st' else err noProgress l
      end
  end.
Definition run {State A} (step : Bytes -> State -> LoopStep State A) l st := runLoop step (S (List.length l)) l st.

Theorem runLoop_sufficient : forall State A (step : Bytes -> State -> LoopStep State A) fuel l st,
  List.length l < fuel -> forall extra, runLoop step fuel l st = runLoop step (fuel+extra) l st.
Proof.
  intros State A step fuel; induction fuel as [|fuel IH]; intros l st h extra; [lia|].
  cbn [runLoop Nat.add]. destruct (step l st) as [r|rest st']; [reflexivity|].
  destruct (List.length rest <? List.length l) eqn:E; [|reflexivity].
  apply Nat.ltb_lt in E; apply IH; lia.
Qed.
Theorem run_unfold : forall State A (step : Bytes -> State -> LoopStep State A) l st,
  run step l st = match step l st with
  | Finished r => r
  | Continue rest st' => if List.length rest <? List.length l then run step rest st' else err noProgress l end.
Proof.
  intros State A step l st; unfold run at 1; cbn [runLoop].
  destruct (step l st) as [r|rest st']; [reflexivity|].
  destruct (List.length rest <? List.length l) eqn:E; [|reflexivity].
  apply Nat.ltb_lt in E. unfold run.
  replace (List.length l) with (S (List.length rest)+(List.length l-S(List.length rest))) by lia.
  symmetry; apply runLoop_sufficient; lia.
Qed.

(** Fuel-free operational semantics of the guarded source loops. *)
Inductive LoopEval {State A} (step : Bytes -> State -> LoopStep State A) :
    Bytes -> State -> NRes A -> Prop :=
  | eval_done : forall l st r, step l st = Finished r -> LoopEval step l st r
  | eval_next : forall l st rest st' r,
      step l st = Continue rest st' -> List.length rest < List.length l ->
      LoopEval step rest st' r -> LoopEval step l st r
  | eval_stalled : forall l st rest st',
      step l st = Continue rest st' -> List.length l <= List.length rest ->
      LoopEval step l st (err noProgress l).
Theorem runLoop_correct : forall State A (step : Bytes -> State -> LoopStep State A) fuel l st,
  List.length l < fuel -> LoopEval step l st (runLoop step fuel l st).
Proof.
  intros State A step fuel; induction fuel as [|fuel IH]; intros l st Hfuel; [lia|].
  cbn [runLoop]. destruct (step l st) as [r|rest st'] eqn:E.
  - apply eval_done; exact E.
  - destruct (List.length rest <? List.length l) eqn:Hlt.
    + apply Nat.ltb_lt in Hlt. eapply eval_next; [exact E|exact Hlt|]. apply IH; lia.
    + apply Nat.ltb_ge in Hlt. eapply eval_stalled; eauto.
Qed.
Theorem run_correct : forall State A (step : Bytes -> State -> LoopStep State A) l st,
  LoopEval step l st (run step l st).
Proof. intros; unfold run; apply runLoop_correct; lia. Qed.
Theorem run_complete : forall State A (step : Bytes -> State -> LoopStep State A) l st r,
  LoopEval step l st r -> run step l st = r.
Proof.
  intros State A step l st r H; induction H; rewrite run_unfold,H.
  - reflexivity.
  - apply Nat.ltb_lt in H0; rewrite H0; exact IHLoopEval.
  - apply Nat.ltb_ge in H0; rewrite H0; reflexivity.
Qed.
Theorem run_spec : forall State A (step : Bytes -> State -> LoopStep State A) l st r,
  run step l st = r <-> LoopEval step l st r.
Proof. split; [intro E; rewrite <- E; apply run_correct|apply run_complete]. Qed.
Theorem loop_deterministic : forall State A (step : Bytes -> State -> LoopStep State A) l st r r',
  LoopEval step l st r -> LoopEval step l st r' -> r = r'.
Proof. intros; apply run_complete in H; apply run_complete in H0; congruence. Qed.

Definition keyTable : list (Bytes * Key) := [
  (bytes "all",kAll);
  (bytes "app",kApp);
  (bytes "arg",kArg);
  (bytes "axiom",kAxiom);
  (bytes "binderInfo",kBinderInfo);
  (bytes "body",kBody);
  (bytes "bvar",kBvar);
  (bytes "cidx",kCidx);
  (bytes "const",kConst);
  (bytes "ctor",kCtor);
  (bytes "ctors",kCtors);
  (bytes "def",kDef);
  (bytes "fn",kFn);
  (bytes "forallE",kForallE);
  (bytes "hints",kHints);
  (bytes "i",kI);
  (bytes "idx",kIdx);
  (bytes "ie",kIe);
  (bytes "il",kIl);
  (bytes "imax",kImax);
  (bytes "in",kIn);
  (bytes "induct",kInduct);
  (bytes "inductive",kInductive);
  (bytes "isRec",kIsRec);
  (bytes "isReflexive",kIsReflexive);
  (bytes "isUnsafe",kIsUnsafe);
  (bytes "k",kK);
  (bytes "kind",kKind);
  (bytes "lam",kLam);
  (bytes "letE",kLetE);
  (bytes "levelParams",kLevelParams);
  (bytes "max",kMax);
  (bytes "meta",kMeta);
  (bytes "name",kName);
  (bytes "natVal",kNatVal);
  (bytes "nfields",kNfields);
  (bytes "nondep",kNondep);
  (bytes "num",kNum);
  (bytes "numFields",kNumFields);
  (bytes "numIndices",kNumIndices);
  (bytes "numMinors",kNumMinors);
  (bytes "numMotives",kNumMotives);
  (bytes "numNested",kNumNested);
  (bytes "numParams",kNumParams);
  (bytes "opaque",kOpaque);
  (bytes "param",kParam);
  (bytes "pre",kPre);
  (bytes "proj",kProj);
  (bytes "quot",kQuot);
  (bytes "recs",kRecs);
  (bytes "regular",kRegular);
  (bytes "rhs",kRhs);
  (bytes "rules",kRules);
  (bytes "safety",kSafety);
  (bytes "sort",kSort);
  (bytes "str",kStr);
  (bytes "strVal",kStrVal);
  (bytes "struct",kStruct);
  (bytes "succ",kSucc);
  (bytes "thm",kThm);
  (bytes "type",kType);
  (bytes "typeName",kTypeName);
  (bytes "types",kTypes);
  (bytes "us",kUs);
  (bytes "value",kValue)].

Fixpoint keyLookup key table := match table with
  | [] => kUnknown
  | (spelling,k) :: rest => if bytesEq key spelling then k else keyLookup key rest
  end.
Definition keyOf key := keyLookup key keyTable.
Definition naiveValue l := match dropWhile isWs l with
  | 58 :: r => Some (dropWhile isWs r) | _ => None end.
Definition listStep {A} (start : nat -> bool) (item : Bytes -> NRes A)
  (l : Bytes) (state : list A * bool) : LoopStep (list A * bool) (list A) :=
  let '(acc,wantItem) := state in
  match l with
  | [] => Finished (err expectedList [])
  | c :: l' =>
    if isWs c then Continue l' (acc,wantItem)
    else if Nat.eqb c 93 then
      if wantItem && negb (Nat.eqb (List.length acc) 0) then Finished (err expectedList l)
      else Finished (ok (rev acc) l')
    else if Nat.eqb c 44 then
      if wantItem then Finished (err expectedList l) else Continue l' (acc,true)
    else if start c then
      if negb wantItem then Finished (err expectedList l) else
      match item l with err t r => Finished (err t r) | ok x rest => Continue rest (x::acc,false) end
    else Finished (err expectedList l)
  end.
Definition naiveList {A} (start : nat -> bool) (item : Bytes -> NRes A) l : NRes (list A) :=
  match l with 91 :: l' => run (listStep start item) l' ([],true) | _ => err expectedList l end.
Definition naiveNatList := naiveList isDigit naiveNat.
Definition naiveHints l : NRes HintsRec :=
  match l with
  | 34 :: l' =>
    match naiveLit "abbrev""" l' with Some r => ok HRAbbrev r | None =>
    match naiveLit "opaque""" l' with Some r => ok HROpaque r | None => err badHints l end end
  | 123 :: l' =>
    match dropWhile isWs l' with
    | (34 :: p') as p =>
      match naiveKeyBody p' with
      | None => err badHints p
      | Some (key,r1) => match keyOf key with
        | kRegular => match naiveValue r1 with
          | None => err expectedColon p
          | Some lv => match naiveNum lv with
            | None => err expectedNat lv
            | Some (n,r2) => match dropWhile isWs r2 with
              | 125 :: rest => ok (HRRegular n) rest | q => err expectedComma q end end end
        | _ => err badHints p end end
    | _ => err badHints l end
  | _ => err badHints l end.
Definition skipBracedStep l depth : LoopStep nat unit :=
  match l with
  | [] => Finished (err expectedObject [])
  | c :: l' =>
    if Nat.eqb c 34 then match naiveStrBody l' with
      | None => Finished (err expectedObject l)
      | Some (_,r) => Continue r depth end
    else if Nat.eqb c 10 then Finished (err expectedObject l)
    else if Nat.eqb c 123 || Nat.eqb c 91 then Continue l' (S depth)
    else if Nat.eqb c 125 || Nat.eqb c 93 then match depth with
      | 0 => Finished (ok tt l') | S d => Continue l' d end
    else Continue l' depth end.
Definition naiveSkipBraced l depth := match run skipBracedStep l depth with
  | ok _ rest => Some rest | err _ _ => None end.
Record Slot (State : Type) := mkSlot { slotMask : nat; slotRead : Bytes -> State -> NRes State }.
Arguments slotMask {State} _.
Arguments slotRead {State} _ _ _.
Definition slotOf {State A} mask (scan : Bytes -> NRes A) (put : A -> State -> State) : Slot State :=
  mkSlot mask (fun l st => resultMap (fun x => put x st) (scan l)).
Definition slotDrop {State A} mask (scan : Bytes -> NRes A) : Slot State := slotOf mask scan (fun _ st => st).
Record ObjState (State : Type) := mkObjState { objWant : bool; objSeen : nat; objValue : State }.
Arguments mkObjState {State} _ _ _.
Definition objectStep {State} (fields : Key -> option (Slot State)) required
  l (st : ObjState State) : LoopStep (ObjState State) State :=
  let '(mkObjState want seen value) := st in
  match l with
  | [] => Finished (err expectedComma [])
  | c :: l' =>
    if isWs c then Continue l' (mkObjState want seen value)
    else if Nat.eqb c 125 then
      if want && negb (Nat.eqb seen 0) then Finished (err expectedKey l)
      else if negb (Nat.eqb (Nat.land seen required) required) then Finished (err missingKey l)
      else Finished (ok value l')
    else if Nat.eqb c 44 then
      if want then Finished (err expectedKey l) else Continue l' (mkObjState true seen value)
    else if Nat.eqb c 34 then
      if negb want then Finished (err expectedComma l) else
      match naiveKeyBody l' with
      | None => Finished (err expectedKey l)
      | Some (key,r1) => match naiveValue r1 with
        | None => Finished (err expectedColon l)
        | Some lv => match fields (keyOf key) with
          | None => Finished (err unknownKey l)
          | Some slot => if negb (Nat.eqb (Nat.land seen (slotMask slot)) 0) then Finished (err duplicateKey l)
            else match slotRead slot lv value with
              | err t r => Finished (err t r)
              | ok value' rest => Continue rest (mkObjState false (Nat.lor seen (slotMask slot)) value') end
          end end end
    else Finished (err expectedComma l)
  end.
Definition naiveObject {State A} fields required (initial : State) (finish : State -> A) l : NRes A :=
  match l with
  | 123 :: l' => resultMap finish (run (objectStep fields required) l' (mkObjState true 0 initial))
  | _ => err expectedObject l end.

Definition strNameFields k : option (Slot (nat * Bytes)) := match k with
  | kPre => Some (slotOf 1 naiveNat (fun p st => (p,snd st)))
  | kStr => Some (slotOf 2 naiveStr (fun s st => (fst st,s))) | _ => None end.
Definition naiveStrName := naiveObject strNameFields 3 (0,[]) (fun st => NRStr (fst st) (snd st)).
Definition numNameFields k : option (Slot (nat * nat)) := match k with
  | kI => Some (slotOf 1 naiveNat (fun n st => (n,snd st)))
  | kPre => Some (slotOf 2 naiveNat (fun p st => (fst st,p))) | _ => None end.
Definition naiveNumName := naiveObject numNameFields 3 (0,0) (fun st => NRNum (snd st) (fst st)).
Definition appFields k : option (Slot (nat * nat)) := match k with
  | kArg => Some (slotOf 1 naiveNat (fun a st => (a,snd st)))
  | kFn => Some (slotOf 2 naiveNat (fun f st => (fst st,f))) | _ => None end.
Definition naiveAppExpr := naiveObject appFields 3 (0,0) (fun st => ERApp (snd st) (fst st)).
Definition binderFields k : option (Slot (nat * nat)) := match k with
  | kBinderInfo => Some (slotDrop 1 naiveBinderInfo)
  | kBody => Some (slotOf 2 naiveNat (fun b st => (b,snd st)))
  | kName => Some (slotDrop 4 naiveNat)
  | kType => Some (slotOf 8 naiveNat (fun t st => (fst st,t))) | _ => None end.
Definition naiveLamExpr := naiveObject binderFields 15 (0,0) (fun st => ERLam (snd st) (fst st)).
Definition naiveForallExpr := naiveObject binderFields 15 (0,0) (fun st => ERForall (snd st) (fst st)).
Definition letFields k : option (Slot (nat * nat * nat)) := match k with
  | kBody => Some (slotOf 1 naiveNat (fun b st => let '(_,t,v) := st in (b,t,v)))
  | kName => Some (slotDrop 2 naiveNat)
  | kNondep => Some (slotDrop 4 naiveBool)
  | kType => Some (slotOf 8 naiveNat (fun t st => let '(b,_,v) := st in (b,t,v)))
  | kValue => Some (slotOf 16 naiveNat (fun v st => let '(b,t,_) := st in (b,t,v))) | _ => None end.
Definition naiveLetExpr := naiveObject letFields 27 (0,0,0) (fun st => let '(b,t,v) := st in ERLet t v b).
Definition constFields k : option (Slot (nat * list nat)) := match k with
  | kName => Some (slotOf 1 naiveNat (fun n st => (n,snd st)))
  | kUs => Some (slotOf 2 naiveNatList (fun us st => (fst st,us))) | _ => None end.
Definition naiveConstExpr := naiveObject constFields 3 (0,[]) (fun st => ERConst (fst st) (snd st)).
Definition projFields k : option (Slot (nat * nat * nat)) := match k with
  | kIdx => Some (slotOf 1 naiveNat (fun i st => let '(_,s,t) := st in (i,s,t)))
  | kStruct => Some (slotOf 2 naiveNat (fun s st => let '(i,_,t) := st in (i,s,t)))
  | kTypeName => Some (slotOf 4 naiveNat (fun t st => let '(i,s,_) := st in (i,s,t))) | _ => None end.
Definition naiveProjExpr := naiveObject projFields 7 (0,0,0) (fun st => let '(i,s,t) := st in ERProj t i s).
Definition set_cvName x (r : CVRec) := mkCVRec x (cvLevelParams r) (cvType r).
Definition set_cvLevelParams x (r : CVRec) := mkCVRec (cvName r) x (cvType r).
Definition set_cvType x (r : CVRec) := mkCVRec (cvName r) (cvLevelParams r) x.
Definition set_ruleCtor x (r : RuleRec) := mkRuleRec x (ruleNfields r) (ruleRhs r).
Definition set_ruleNfields x (r : RuleRec) := mkRuleRec (ruleCtor r) x (ruleRhs r).
Definition set_ruleRhs x (r : RuleRec) := mkRuleRec (ruleCtor r) (ruleNfields r) x.
Definition set_typeCV x (r : IndTypeRec) := mkIndTypeRec x (typeCtors r) (typeIsRec r) (typeIsReflexive r) (typeIsUnsafe r) (typeNumIndices r) (typeNumNested r) (typeNumParams r).
Definition set_typeCtors x (r : IndTypeRec) := mkIndTypeRec (typeCV r) x (typeIsRec r) (typeIsReflexive r) (typeIsUnsafe r) (typeNumIndices r) (typeNumNested r) (typeNumParams r).
Definition set_typeIsRec x (r : IndTypeRec) := mkIndTypeRec (typeCV r) (typeCtors r) x (typeIsReflexive r) (typeIsUnsafe r) (typeNumIndices r) (typeNumNested r) (typeNumParams r).
Definition set_typeIsReflexive x (r : IndTypeRec) := mkIndTypeRec (typeCV r) (typeCtors r) (typeIsRec r) x (typeIsUnsafe r) (typeNumIndices r) (typeNumNested r) (typeNumParams r).
Definition set_typeIsUnsafe x (r : IndTypeRec) := mkIndTypeRec (typeCV r) (typeCtors r) (typeIsRec r) (typeIsReflexive r) x (typeNumIndices r) (typeNumNested r) (typeNumParams r).
Definition set_typeNumIndices x (r : IndTypeRec) := mkIndTypeRec (typeCV r) (typeCtors r) (typeIsRec r) (typeIsReflexive r) (typeIsUnsafe r) x (typeNumNested r) (typeNumParams r).
Definition set_typeNumNested x (r : IndTypeRec) := mkIndTypeRec (typeCV r) (typeCtors r) (typeIsRec r) (typeIsReflexive r) (typeIsUnsafe r) (typeNumIndices r) x (typeNumParams r).
Definition set_typeNumParams x (r : IndTypeRec) := mkIndTypeRec (typeCV r) (typeCtors r) (typeIsRec r) (typeIsReflexive r) (typeIsUnsafe r) (typeNumIndices r) (typeNumNested r) x.
Definition set_ctorCV x (r : IndCtorRec) := mkIndCtorRec x (ctorIsUnsafe r) (ctorNumFields r) (ctorNumParams r) (ctorCidx r) (ctorInduct r).
Definition set_ctorIsUnsafe x (r : IndCtorRec) := mkIndCtorRec (ctorCV r) x (ctorNumFields r) (ctorNumParams r) (ctorCidx r) (ctorInduct r).
Definition set_ctorNumFields x (r : IndCtorRec) := mkIndCtorRec (ctorCV r) (ctorIsUnsafe r) x (ctorNumParams r) (ctorCidx r) (ctorInduct r).
Definition set_ctorNumParams x (r : IndCtorRec) := mkIndCtorRec (ctorCV r) (ctorIsUnsafe r) (ctorNumFields r) x (ctorCidx r) (ctorInduct r).
Definition set_ctorCidx x (r : IndCtorRec) := mkIndCtorRec (ctorCV r) (ctorIsUnsafe r) (ctorNumFields r) (ctorNumParams r) x (ctorInduct r).
Definition set_ctorInduct x (r : IndCtorRec) := mkIndCtorRec (ctorCV r) (ctorIsUnsafe r) (ctorNumFields r) (ctorNumParams r) (ctorCidx r) x.
Definition set_recCV x (r : IndRecRec) := mkIndRecRec x (recIsUnsafe r) (recK r) (recNumIndices r) (recNumMinors r) (recNumMotives r) (recNumParams r) (recRules r).
Definition set_recIsUnsafe x (r : IndRecRec) := mkIndRecRec (recCV r) x (recK r) (recNumIndices r) (recNumMinors r) (recNumMotives r) (recNumParams r) (recRules r).
Definition set_recK x (r : IndRecRec) := mkIndRecRec (recCV r) (recIsUnsafe r) x (recNumIndices r) (recNumMinors r) (recNumMotives r) (recNumParams r) (recRules r).
Definition set_recNumIndices x (r : IndRecRec) := mkIndRecRec (recCV r) (recIsUnsafe r) (recK r) x (recNumMinors r) (recNumMotives r) (recNumParams r) (recRules r).
Definition set_recNumMinors x (r : IndRecRec) := mkIndRecRec (recCV r) (recIsUnsafe r) (recK r) (recNumIndices r) x (recNumMotives r) (recNumParams r) (recRules r).
Definition set_recNumMotives x (r : IndRecRec) := mkIndRecRec (recCV r) (recIsUnsafe r) (recK r) (recNumIndices r) (recNumMinors r) x (recNumParams r) (recRules r).
Definition set_recNumParams x (r : IndRecRec) := mkIndRecRec (recCV r) (recIsUnsafe r) (recK r) (recNumIndices r) (recNumMinors r) (recNumMotives r) x (recRules r).
Definition set_recRules x (r : IndRecRec) := mkIndRecRec (recCV r) (recIsUnsafe r) (recK r) (recNumIndices r) (recNumMinors r) (recNumMotives r) (recNumParams r) x.
Definition ruleFields k : option (Slot RuleRec) := match k with
  | kCtor => Some (slotOf 1 naiveNat set_ruleCtor)
  | kNfields => Some (slotOf 2 naiveNat set_ruleNfields)
  | kRhs => Some (slotOf 4 naiveNat set_ruleRhs)
  | _ => None end.
Definition naiveRule := naiveObject ruleFields 7 (mkRuleRec 0 0 0) (fun x => x).
Definition naiveRules := naiveList (Nat.eqb 123) naiveRule.
Definition indRecFields k : option (Slot IndRecRec) := match k with
  | kAll => Some (slotDrop 1 naiveNatList)
  | kIsUnsafe => Some (slotOf 2 naiveBool set_recIsUnsafe)
  | kK => Some (slotOf 4 naiveBool set_recK)
  | kLevelParams => Some (slotOf 8 naiveNatList (fun x r => set_recCV (set_cvLevelParams x (recCV r)) r))
  | kName => Some (slotOf 16 naiveNat (fun x r => set_recCV (set_cvName x (recCV r)) r))
  | kNumIndices => Some (slotOf 32 naiveNat set_recNumIndices)
  | kNumMinors => Some (slotOf 64 naiveNat set_recNumMinors)
  | kNumMotives => Some (slotOf 128 naiveNat set_recNumMotives)
  | kNumParams => Some (slotOf 256 naiveNat set_recNumParams)
  | kRules => Some (slotOf 512 naiveRules set_recRules)
  | kType => Some (slotOf 1024 naiveNat (fun x r => set_recCV (set_cvType x (recCV r)) r))
  | _ => None end.
Definition naiveIndRec := naiveObject indRecFields 2046 (mkIndRecRec (mkCVRec 0 [] 0) false false 0 0 0 0 []) (fun x => x).
Definition naiveIndRecs := naiveList (Nat.eqb 123) naiveIndRec.
Definition indTypeFields k : option (Slot IndTypeRec) := match k with
  | kAll => Some (slotDrop 1 naiveNatList)
  | kCtors => Some (slotOf 2 naiveNatList set_typeCtors)
  | kIsRec => Some (slotOf 4 naiveBool set_typeIsRec)
  | kIsReflexive => Some (slotOf 8 naiveBool set_typeIsReflexive)
  | kIsUnsafe => Some (slotOf 16 naiveBool set_typeIsUnsafe)
  | kLevelParams => Some (slotOf 32 naiveNatList (fun x r => set_typeCV (set_cvLevelParams x (typeCV r)) r))
  | kName => Some (slotOf 64 naiveNat (fun x r => set_typeCV (set_cvName x (typeCV r)) r))
  | kNumIndices => Some (slotOf 128 naiveNat set_typeNumIndices)
  | kNumNested => Some (slotOf 256 naiveNat set_typeNumNested)
  | kNumParams => Some (slotOf 512 naiveNat set_typeNumParams)
  | kType => Some (slotOf 1024 naiveNat (fun x r => set_typeCV (set_cvType x (typeCV r)) r))
  | _ => None end.
Definition naiveIndType := naiveObject indTypeFields 2046 (mkIndTypeRec (mkCVRec 0 [] 0) [] false false false 0 0 0) (fun x => x).
Definition naiveIndTypes := naiveList (Nat.eqb 123) naiveIndType.
Definition indCtorFields k : option (Slot IndCtorRec) := match k with
  | kCidx => Some (slotOf 1 naiveNat (fun x r => set_ctorCidx (Some x) r))
  | kInduct => Some (slotOf 2 naiveNat (fun x r => set_ctorInduct (Some x) r))
  | kIsUnsafe => Some (slotOf 4 naiveBool set_ctorIsUnsafe)
  | kLevelParams => Some (slotOf 8 naiveNatList (fun x r => set_ctorCV (set_cvLevelParams x (ctorCV r)) r))
  | kName => Some (slotOf 16 naiveNat (fun x r => set_ctorCV (set_cvName x (ctorCV r)) r))
  | kNumFields => Some (slotOf 32 naiveNat set_ctorNumFields)
  | kNumParams => Some (slotOf 64 naiveNat set_ctorNumParams)
  | kType => Some (slotOf 128 naiveNat (fun x r => set_ctorCV (set_cvType x (ctorCV r)) r))
  | _ => None end.
Definition naiveIndCtor := naiveObject indCtorFields 252 (mkIndCtorRec (mkCVRec 0 [] 0) false 0 0 None None) (fun x => x).
Definition naiveIndCtors := naiveList (Nat.eqb 123) naiveIndCtor.
Record DeclFields := mkDeclFields {
  declCV : CVRec; declUnsafe : bool; declValue : nat; declHints : HintsRec; declSafety : Bytes; declKind : Bytes
}.
Definition initialDecl := mkDeclFields (mkCVRec 0 [] 0) false 0 (HRRegular 0) [] [].
Definition set_declCV x (r : DeclFields) := mkDeclFields x (declUnsafe r) (declValue r) (declHints r) (declSafety r) (declKind r).
Definition set_declUnsafe x (r : DeclFields) := mkDeclFields (declCV r) x (declValue r) (declHints r) (declSafety r) (declKind r).
Definition set_declValue x (r : DeclFields) := mkDeclFields (declCV r) (declUnsafe r) x (declHints r) (declSafety r) (declKind r).
Definition set_declHints x (r : DeclFields) := mkDeclFields (declCV r) (declUnsafe r) (declValue r) x (declSafety r) (declKind r).
Definition set_declSafety x (r : DeclFields) := mkDeclFields (declCV r) (declUnsafe r) (declValue r) (declHints r) x (declKind r).
Definition set_declKind x (r : DeclFields) := mkDeclFields (declCV r) (declUnsafe r) (declValue r) (declHints r) (declSafety r) x.
Definition cvSlots maskAll maskLps maskName maskType k : option (Slot DeclFields) := match k with
  | kAll => Some (slotDrop maskAll naiveNatList)
  | kLevelParams => Some (slotOf maskLps naiveNatList (fun ls d => set_declCV (set_cvLevelParams ls (declCV d)) d))
  | kName => Some (slotOf maskName naiveNat (fun n d => set_declCV (set_cvName n (declCV d)) d))
  | kType => Some (slotOf maskType naiveNat (fun ty d => set_declCV (set_cvType ty (declCV d)) d))
  | _ => None end.
Definition axiomFields k : option (Slot DeclFields) := match k with
  | kIsUnsafe => Some (slotOf 1 naiveBool set_declUnsafe)
  | kLevelParams => Some (slotOf 2 naiveNatList (fun ls d => set_declCV (set_cvLevelParams ls (declCV d)) d))
  | kName => Some (slotOf 4 naiveNat (fun n d => set_declCV (set_cvName n (declCV d)) d))
  | kType => Some (slotOf 8 naiveNat (fun ty d => set_declCV (set_cvType ty (declCV d)) d))
  | _ => None end.
Definition naiveAxiomDecl := naiveObject axiomFields 15 initialDecl (fun d => DRAx (declCV d) (declUnsafe d)).
Definition defFields k : option (Slot DeclFields) := match k with
  | kHints => Some (slotOf 2 naiveHints set_declHints)
  | kSafety => Some (slotOf 16 naiveStr set_declSafety)
  | kValue => Some (slotOf 64 naiveNat set_declValue)
  | k => cvSlots 1 4 8 32 k end.
Definition naiveDefDecl := naiveObject defFields 124 initialDecl (fun d => DRDef (declCV d) (declValue d) (declHints d) (declSafety d)).
Definition thmFields k : option (Slot DeclFields) := match k with
  | kValue => Some (slotOf 16 naiveNat set_declValue) | k => cvSlots 1 2 4 8 k end.
Definition naiveThmDecl := naiveObject thmFields 30 initialDecl (fun d => DRThm (declCV d) (declValue d)).
Definition opaqueFields k : option (Slot DeclFields) := match k with
  | kIsUnsafe => Some (slotOf 2 naiveBool set_declUnsafe)
  | kValue => Some (slotOf 32 naiveNat set_declValue) | k => cvSlots 1 4 8 16 k end.
Definition naiveOpaqueDecl := naiveObject opaqueFields 62 initialDecl (fun d => DROpaque (declCV d) (declValue d) (declUnsafe d)).
Definition quotFields k : option (Slot DeclFields) := match k with
  | kKind => Some (slotOf 1 naiveStr set_declKind)
  | kLevelParams => Some (slotOf 2 naiveNatList (fun ls d => set_declCV (set_cvLevelParams ls (declCV d)) d))
  | kName => Some (slotOf 4 naiveNat (fun n d => set_declCV (set_cvName n (declCV d)) d))
  | kType => Some (slotOf 8 naiveNat (fun ty d => set_declCV (set_cvType ty (declCV d)) d))
  | _ => None end.
Definition naiveQuotDecl := naiveObject quotFields 15 initialDecl (fun d => DRQuot (declCV d) (declKind d)).
Definition indFields k : option (Slot (list IndCtorRec * list IndRecRec * list IndTypeRec)) := match k with
  | kAll => Some (slotDrop 1 naiveNatList)
  | kCtors => Some (slotOf 2 naiveIndCtors (fun cs st => let '(_,rs,ts) := st in (cs,rs,ts)))
  | kIsUnsafe => Some (slotDrop 4 naiveBool)
  | kRecs => Some (slotOf 8 naiveIndRecs (fun rs st => let '(cs,_,ts) := st in (cs,rs,ts)))
  | kTypes => Some (slotOf 16 naiveIndTypes (fun ts st => let '(cs,rs,_) := st in (cs,rs,ts)))
  | _ => None end.
Definition naiveIndDecl := naiveObject indFields 26 ([],[],[]) (fun st => let '(cs,rs,ts) := st in DRInd ts cs rs).
Definition naiveLevelPair (imax : bool) l :=
  match naiveNatList l with
  | err t r => err t r
  | ok [a;b] rest => ok (LPLevel (if imax then LRIMax a b else LRMax a b)) rest
  | ok _ _ => err expectedList l end.
Definition naiveHeader l : NRes LinePayload := match l with
  | 123 :: rest => match naiveSkipBraced rest 0 with
    | Some rest' => ok LPHeader rest' | None => err expectedObject l end
  | _ => err expectedObject l end.
Definition payloadParser k : option (Bytes -> NRes LinePayload) := match k with
  | kBvar => Some (fun l => resultMap (fun n => LPExpr (ERBvar n)) (naiveNat l))
  | kSort => Some (fun l => resultMap (fun n => LPExpr (ERSort n)) (naiveNat l))
  | kSucc => Some (fun l => resultMap (fun n => LPLevel (LRSucc n)) (naiveNat l))
  | kParam => Some (fun l => resultMap (fun n => LPLevel (LRParam n)) (naiveNat l))
  | kMax => Some (naiveLevelPair false) | kImax => Some (naiveLevelPair true)
  | kStr => Some (fun l => resultMap LPName (naiveStrName l))
  | kNum => Some (fun l => resultMap LPName (naiveNumName l))
  | kApp => Some (fun l => resultMap LPExpr (naiveAppExpr l))
  | kLam => Some (fun l => resultMap LPExpr (naiveLamExpr l))
  | kForallE => Some (fun l => resultMap LPExpr (naiveForallExpr l))
  | kLetE => Some (fun l => resultMap LPExpr (naiveLetExpr l))
  | kConst => Some (fun l => resultMap LPExpr (naiveConstExpr l))
  | kProj => Some (fun l => resultMap LPExpr (naiveProjExpr l))
  | kNatVal => Some (fun l => resultMap (fun n => LPExpr (ERNatVal n)) (naiveQuotedNat l))
  | kStrVal => Some (fun l => resultMap (fun s => LPExpr (ERStrVal s)) (naiveStr l))
  | kAxiom => Some (fun l => resultMap LPDecl (naiveAxiomDecl l))
  | kDef => Some (fun l => resultMap LPDecl (naiveDefDecl l))
  | kThm => Some (fun l => resultMap LPDecl (naiveThmDecl l))
  | kOpaque => Some (fun l => resultMap LPDecl (naiveOpaqueDecl l))
  | kQuot => Some (fun l => resultMap LPDecl (naiveQuotDecl l))
  | kInductive => Some (fun l => resultMap LPDecl (naiveIndDecl l))
  | kMeta => Some naiveHeader | _ => None end.
Record LineState := mkLineState { lineWant : bool; lineIndex : option (IdxKey * nat); linePayload : LinePayload }.
Definition indexKey k := match k with kIn => Some IdxIn | kIl => Some IdxIl | kIe => Some IdxIe | _ => None end.
Definition lineStep l (st : LineState) : LoopStep LineState LineRec :=
  let '(mkLineState want idx pl) := st in
  match l with
  | [] => Finished (err expectedComma [])
  | c :: rest =>
    if isWs c then Continue rest st
    else if Nat.eqb c 125 then
      if want && ((match idx with Some _ => true | None => false end) || negb (isAbsent pl))
        then Finished (err expectedKey l)
      else match pl,idx with
        | LPName r,Some (IdxIn,i) => Finished (ok (LRName i r) rest)
        | LPLevel r,Some (IdxIl,i) => Finished (ok (LRLevel i r) rest)
        | LPExpr r,Some (IdxIe,i) => Finished (ok (LRExpr i r) rest)
        | LPDecl d,None => Finished (ok (LRDecl d) rest)
        | LPHeader,None => Finished (ok LRHeader rest)
        | LPAbsent,_ => Finished (err missingKey l)
        | _,_ => Finished (err mixedKeys l) end
    else if Nat.eqb c 44 then
      if want then Finished (err expectedKey l) else Continue rest (mkLineState true idx pl)
    else if Nat.eqb c 34 then
      if negb want then Finished (err expectedComma l) else
      match naiveKeyBody rest with
      | None => Finished (err expectedKey l)
      | Some (key,r1) => match naiveValue r1 with
        | None => Finished (err expectedColon l)
        | Some lv => let k := keyOf key in
          match indexKey k with
          | Some ik => match idx with
            | Some _ => Finished (err duplicateKey l)
            | None => match naiveNum lv with
              | None => Finished (err expectedNat lv)
              | Some (n,r) => Continue r (mkLineState false (Some (ik,n)) pl) end end
          | None => match payloadParser k with
            | None => Finished (err unknownKey l)
            | Some parse => if negb (isAbsent pl) then Finished (err duplicateKey l) else
              match parse lv with err t r => Finished (err t r)
                | ok payload r => Continue r (mkLineState false idx payload) end
            end end end end
    else Finished (err expectedComma l)
  end.
Definition naiveLine l : NRes (LineRec * option Bytes) :=
  match dropWhile isWs l with
  | [] => ok (LRBlank,None) []
  | 10 :: rest => ok (LRBlank,Some rest) rest
  | 123 :: l' => match run lineStep l' (mkLineState true None LPAbsent) with
    | err t r => err t r
    | ok value l2 => match dropWhile isWs l2 with
      | 10 :: rest => ok (value,Some rest) rest
      | [] => ok (value,None) []
      | l3 => err trailing l3 end end
  | l1 => err expectedObject l1 end.
(** A line without its newline, for the existing list-of-lines interface. *)
Definition scanRecord l : NRes LineRec := match naiveLine l with
  | ok (r,None) rest => ok r rest
  | ok (_,Some _) rest => err trailing rest
  | err t rest => err t rest end.

End Scan.
