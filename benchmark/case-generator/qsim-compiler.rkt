#lang racket
(require (for-syntax syntax/parse)
         racket/format)
(require racket/trace)
(provide define-gate define-permutation to-gate to-permutation
         to-unitary define-unitary
         para casc n-casc
         scircuit qcircuit
         hadamard x cx mcx
         rx ry rz phase
         val->bits apply-gate apply-circ empty-circ
         count-gates
         to-iso to-iso/port
         to-qiskit to-qiskit/port
         to-qasm to-qasm/port
         to-quimb to-quimb/port
         to-cirq to-cirq/port
         threads-number
         amplitude-default-case-number
         qiskit-variant
         qsim-variant
         quimb-variant)

(define threads-number
  (make-parameter (inexact->exact (ceiling (/ (processor-count) 2)))))

(define amplitude-default-case-number
  (make-parameter 128))

(define (amplitude-case-number size number)
  (min (expt 2 size) number))

;;; Variant of Qiskit output: marginal | dense | amplitude
(define qiskit-variant
  (make-parameter 'dense))

;;; Variant of qsim output: marginal | dense | amplitude
(define qsim-variant
  (make-parameter 'dense))

;;; Variant of quimb circuit: circuit | circuit-mps | circuit-perm-mps
;;; Variant of quimb output: dense | compact | marginal | amplitude
(define quimb-variant
  (make-parameter '(circuit . dense)))

;;; Spec of the case generator:
;;; Prog      ::= Main
;;; Main      ::= Circ Nat ; apply a circuit to the initial input
;;; Circ      ::= circuit | unitary | scircuit | qcircuit
;;; circuit   ::= (circuit Symbol Nat Spec ...)
;;; unitary   ::= (unitary Symbol Nat Map)
;;; scircuit  ::= (scircuit Symbol Nat SSpec ...)
;;; qcircuit  ::= (scircuit Symbol Nat Spec ...)
;;; Spec      ::= (para Circ Ids) | (casc Spec ...) | (Circ Ids) | Symbol
;;; ScircSpec ::= (Exp Exp) ...
;;; Exp       ::= String | Symbol | #t | #f | () |
;;;               (let ((var (Symbol Exp))) Exp) | (Exp) | (Exp . Exp)
;;; Ids       ::= (range Nat Nat) | Nat | Nat ...

(define-struct circuit
  (name size spec)
  #:transparent)

(define-struct unitary
  (name size mapping)
  #:transparent)

;;; for iso
(define-struct scircuit
  (name size spec)
  #:transparent)

;;; for qiskit, qasm
(define-struct qcircuit
  (name size spec)
  #:transparent)

(define (gate-name gate)
  (match gate
    ((circuit name _ _) name)
    ((unitary name _ _) name)
    ((scircuit name _ _) name)
    ((qcircuit name _ _) name)))

(define (gate-size gate)
  (match gate
    ((circuit _ size _) size)
    ((unitary _ size _) size)
    ((scircuit _ size _) size)
    ((qcircuit _ size _) size)))

(define (gate-spec gate)
  (match gate
    ((circuit _ _ spec) spec)
    ((unitary _ _ spec) spec)
    ((scircuit _ _ spec) spec)
    ((qcircuit _ _ spec) spec)))

(define hadamard
  (make-circuit 'hadamard 1 '()))

(define x
  (make-circuit 'neg 1 '()))

(define cx
  (make-circuit 'cx 2 '()))

(define swap
  (make-circuit 'swap 2 '()))

(define (mc size)
  (make-circuit 'mc size '()))

(define (rx deg)
  (make-circuit 'rx 1 `(,deg)))

(define (ry deg)
  (make-circuit 'ry 1 `(,deg)))

(define (rz deg)
  (make-circuit 'rz 1 `(,deg)))

(define (phase deg)
  (make-circuit 'phase 1 `(,deg)))

(define (mcx size)
  (make-circuit (string->symbol (format "bmc~a" size))
                size
                (decompose-mcx size (map cons (range size) (range size)))))

(define builtin-gates
  '(hadamard neg cx swap))

(define rotation-gates '(rx ry rz phase))

(define (rotation-deg deg)
  (- deg (* 2 pi (floor (/ deg (* 2 pi))))))

(define (file-writer f name)
  (let ([src (open-output-file name)])
    (f src)
    (close-output-port src)))

(define-syntax (define-gate stx)
  (syntax-parse stx
    [(_ (name size) spec ...)
     #'(define name (to-gate (name size) spec ...))]))

(define-syntax (to-gate stx)
  (syntax-parse stx
    [(_ (name size) spec ...)
     #'(make-circuit 'name size (casc spec ...))]))

(define make-value-table
  (λ (f qnum-in qnum-out)
    (let ((in-bit (expt 2 qnum-in))
          (out-bit (expt 2 qnum-out)))
      (append*
       (for/list ((x (range in-bit)))
         (for/list ((y (range out-bit)))
           (list (+ (arithmetic-shift x qnum-out) (bitwise-xor y (f x)))
                 (+ (arithmetic-shift x qnum-out) y))))))))

(define-syntax (define-unitary stx)
  (syntax-parse stx
    [(_ name in-size out-size f)
     #'(define name (to-unitary name in-size out-size f))]))

(define-syntax (to-unitary stx)
  (syntax-parse stx
    [(_ name in-size out-size f)
     #'(make-unitary 'name (+ in-size out-size) (make-value-table f in-size out-size))]))

(define-syntax (define-permutation stx)
  (syntax-parse stx
    [(_ name in-size out-size f)
     #'(define name (to-permutation name in-size out-size f))]))

(define-syntax (to-permutation stx)
  (syntax-parse stx
    [(_ name in-size out-size f)
     #'(make-circuit 'name (+ in-size out-size) (permutation->gates f in-size out-size))]))

(define (empty-circ) '())

(define (apply-gate gate val)
  (let ((size (gate-size gate)))
    (if (or (< val 0) (>= val (expt 2 size)))
        (error 'apply-gate "Invalid initial value: ~a, must between (0, 2^~a (~a))" val size (expt 2 size))
        (list gate val))))

(define (apply-circ gate . ids)
  (apply-circ* gate ids))

(define (apply-circ* gate ids)
  (list (cons gate ids)))

(define-syntax (para stx)
  (syntax-parse stx
    [(_ gate id ...)
     #'(let* ((g gate)
              (g-size (gate-size g))
              (qids (gate-input id ...))
              (q-num (length qids)))
         (if (zero? (remainder q-num g-size))
             (map (λ (ids) (cons g ids)) (split-list qids g-size))
             (error 'para "qbits spec ~a is not a multiple of gate size ~a" qids (gate-size g))))]))

(define-syntax (casc stx)
  (syntax-parse stx
    [(_ gate ...)
     #'(append (make-spec gate) ...)]))

(define (split-list lst n)
  (if (null? lst)
      '()
      (let-values (((h t) (split-at lst n)))
        (cons h (split-list t n)))))

(define-syntax (make-spec stx)
  (syntax-parse stx
    [(_ ((~datum para) gate id ...))
     #'(para gate id ...)]
    [(_ ((~datum casc) gate ...))
     #'(casc gate ...)]
    [(_ ((~datum unquote) g)) #'g]
    [(_ (gate id ...))
     #'(list (cons gate (gate-input id ...)))]))

(define-syntax (gate-input stx)
  (syntax-parse stx
    [(_ (range s e))
     #'(range s e)]
    [(_ id ...)
     #'(list id ...)]))

(define (n-casc m spec)
  (append* (make-list m spec)))

;;; Compiler to other languages
(define join/port
  (λ (port lst separator)
    (cond
      ((null? lst) (void))
      (else
       (write-string (car lst) port)
       (write-string separator port)
       (join/port port (cdr lst) separator)))))

(define (generate-lines*/port port str . strs)
  (join/port port (flatten (cons str strs)) "\n"))

(define join
  (λ (lst separater)
    (string-append*
     (add-between lst separater))))

(define (generate-lines* str . strs)
  (join (cons str (flatten strs)) "\n"))

(define (new-safe-char char)
  (cond
    [(eqv? #\? char) ""]
    [(eqv? #\! char) ""]
    [(eqv? #\. char) ""]
    [(eqv? #\+ char) ""]
    [(eqv? #\- char) ""]
    [(eqv? #\* char) ""]
    [(eqv? #\/ char) ""]
    [(eqv? #\< char) ""]
    [(eqv? #\> char) ""]
    [(eqv? #\: char) ""]
    [(eqv? #\% char) ""]
    [(eqv? #\^ char) "_cap"]
    [(eqv? #\& char) ""]
    [(eqv? #\~ char) ""]
    [(eqv? #\' char) ""]
    [(and (char>=? char #\0) (char<=? char #\9))
     (string-append "r" (list->string `(,char)))]
    [else (list->string `(,char))]))

(define (raw-safe sym)
  (if (or (symbol? sym) (string? sym))
      (let loop ([l (string->list (if (symbol? sym) (symbol->string sym) sym))])
        (cond
          [(null? l) ""]
          [else (string-append
                 (new-safe-char (car l))
                 (loop (cdr l)))]))
      sym))

(define (make-qbits-str size val)
  (~r val #:base 2 #:min-width size #:pad-string "0"))

(define (make-qbits-strs size number)
  (let* ((state-number (expt 2 size))
         (number (min state-number number)))
    (for/list ((i (in-range number)))
      (make-qbits-str size (quotient (* i state-number) number)))))

;;; Decompose a permutation into a series of one or two permutations
;;; Each two permutations will become a swap
;;;
;;; map-classify : Dict(Nat, Nat) -> List(Dict(Nat, Nat))
;;;
;;; Given a permutation represented as a map, return a list of maps that have no
;;; interaction.
(define (map-classify mapping)
  (cond
    ((null? mapping) '())
    (else (update-or-append (caar mapping) (cadar mapping) (map-classify (cdr mapping))))))

(define (update-or-append k v maps)
  (cond
    ((null? maps) (list (list (list k v))))
    ((assv v (car maps)) (cons (cons (list k v) (car maps)) (cdr maps)))
    (else
     (cons (car maps)
           (update-or-append k v (cdr maps))))))

;;; map-decompose : Dict(Nat, Nat) -> Dict(Nat, Nat)
;;; Given a permutation, decompose it into a list of two permutations.
;;; WARNING: the meaning of the output is different from input!
;;; For example, the input is:
;;;   ((1 2) (2 3) (3 4) (4 5))
;;; The result is in cycle notation:
;;;   ((1 4) (2 4) (3 4))
;;; which can be converted to the equivalent input form of three maps:
;;;   (((1 4) (4 1))
;;;    ((2 4) (4 2))
;;;    ((3 4) (4 4)))
(define (map-decompose mapping)
  (map-decompose-helper
   mapping
   (map (λ (kv) (list (cadr kv) (car kv))) mapping)))

(define (map-decompose-helper mapping reverse-mapping)
  (match mapping
    ('() '())
    (`((,k ,v) . ,mapping^)
     #:when (eqv? k v)
     (map-decompose-helper mapping^ reverse-mapping))
    (`((,k ,v) . ,mapping^)
     (let* ((v^ (cadr (assv k reverse-mapping)))
            (mapping^ (dict-set mapping^ v^ `(,v)))
            (reverse-mapping (dict-set reverse-mapping v `(,v^))))
       (if (eqv? v^ v)
           (list (list k v^))
           (cons (list k v^)
                 (map-decompose-helper mapping^ reverse-mapping)))))))

;;; Decompose a unitary map to transpositions (two-cycles) in cyclic notation.
;;; unitary-decompose : List((Nat, Nat)) -> List((Nat, Nat))
(define (unitary-decompose mapping)
  (append* (map map-decompose (map-classify mapping))))

(define (val->bits size val)
  (map (λ (c) (- (char->integer c) (char->integer #\0)))
       (string->list (make-qbits-str size val))))

;;; Decompose a unitary map to transpositions (two-cycles) in cyclic notation.
;;; permutation->gates : List((Nat, Nat)) -> List(Spec)
(define (permutation->gates f in-size out-size)
  (let* ((size (+ in-size out-size))
         (transpositions (unitary-decompose (make-value-table f in-size out-size)))
         (bits (map (λ (v) (cons (val->bits size (car v)) (val->bits size (cadr v))))
                    transpositions)))
    (append*
     (map (λ (t) (compile-cycle (decompose-cycle (car t) (cdr t) 0)))
          bits))))

;;; Given a unitary (a list of spec), make another controlled unitary
(define (make-mc head-id spec rev)
  (match spec
    (`(,(circuit 'neg 1    '()) . ,_) #:when (equal? spec rev) spec)
    (`(,(circuit 'neg 1    '()) . ,ids) `(,(mc 2) . ,(cons head-id ids)))
    (`(,(circuit 'mc  size '()) . ,ids) `(,(mc (add1 size)) . ,(cons head-id ids)))))

(define (distribute-mc head-id specs)
  (let ((rev (reverse (if (even? (length specs))
                          specs
                          (list-set specs (floor (/ (length specs) 2)) #f)))))
    (map ((curry make-mc) head-id) specs rev)))

(define (pick-zeros bits head-id)
  (match bits
    ('() '())
    (`(0 . ,bits^) (cons head-id (pick-zeros bits^ (add1 head-id))))
    (`(1 . ,bits^) (pick-zeros bits^ (add1 head-id)))))

(define (para-x bits head-id)
  (map ((curry cons) x) ; x : the x gate
       (split-list (pick-zeros bits head-id) 1)))

(define (apply-mc mc ids)
  (list (cons mc ids)))

(define (wrap spec-1 spec)
  (casc ,spec-1 ,spec ,(reverse spec-1)))

;;; Decompose a transposition into a sequence of multicontrol gates and x gates
;;; decompose-cycle : List(Bit) List(Bit) Nat -> List(Spec)
(define (decompose-cycle bits1 bits2 head-id)
  (match `(,bits1 ,bits2)
    (`(,_ ,_) #:when (equal? bits1 bits2) '())
    (`((0 . ,bits1^) (0 . ,bits2^))
     (wrap
      (apply-circ x head-id)
      (distribute-mc head-id (decompose-cycle bits1^ bits2^ (add1 head-id)))))
    (`((0 . ,bits1^) (1 . ,bits2^))
     #:when (equal? bits1^ bits2^)
     (wrap
      (para-x bits1^ (add1 head-id))
      (apply-mc (mc (length bits1)) (reverse (range head-id (+ head-id (length bits1)))))))
    (`((0 . ,bits1^) (1 . ,bits2^))
     (wrap
      (decompose-cycle `(0 . ,bits1^) `(1 . ,bits1^) head-id)
      (decompose-cycle `(1 . ,bits1^) `(1 . ,bits2^) head-id)))
    (`((1 . ,bits1^) (0 . ,bits2^))
     (decompose-cycle `(0 . ,bits2^) `(1 . ,bits1^) head-id))
    (`((1 . ,bits1^) (1 . ,bits2^))
     (distribute-mc head-id (decompose-cycle bits1^ bits2^ (add1 head-id))))))

(define (compile-cycle specs)
  (append* (map process-mcx specs)))

(define (process-mcx spec)
  (match spec
    (`(,(circuit 'mc  size '()) . ,ids)
     (decompose-mcx size (map cons (range size) ids)))
    (_ (list spec))))

;;; Decompose a multi-controlled phase gate into into one-qubit and two-qubit
;;; gate sequences.
(define (mcp deg size id-map)
  (cond
    ((eqv? size 2)
     (casc
      ,(apply-circ (rz (/ deg 2)) (dict-ref id-map 1))
      ,(apply-circ cx (dict-ref id-map 0) (dict-ref id-map 1))
      ,(apply-circ (rz (- (/ deg 2))) (dict-ref id-map 1))
      ,(apply-circ cx (dict-ref id-map 0) (dict-ref id-map 1))
      ,(apply-circ (phase (/ deg 2)) (dict-ref id-map 0))))
    (else
     (casc
      ,(apply-circ (rz (/ deg 2)) (dict-ref id-map (sub1 size)))
      ,(decompose-mcx size id-map)
      ,(apply-circ (rz (- (/ deg 2))) (dict-ref id-map (sub1 size)))
      ,(decompose-mcx size id-map)
      ,(mcp deg (sub1 size) id-map)))))

(define (mcz deg size id-map)
  (casc
   ,(apply-circ hadamard (dict-ref id-map (sub1 size)))
   ,(mcp deg size id-map)
   ,(apply-circ hadamard (dict-ref id-map (sub1 size)))))

(define (decompose-mcx size id-map)
  (cond
    ((eqv? size 1) (apply-circ x (dict-ref id-map 0)))
    ((eqv? size 2) (casc (cx (dict-ref id-map 0) (dict-ref id-map 1))))
    (else
     (let* ((id-1 (dict-ref id-map (- size 2)))
            (id-2 (dict-ref id-map (- size 1)))
            (mcz-map-1 (make-hash `((0 . ,id-1) (1 . ,id-2))))
            (mcz-map-2 (dict-set id-map (- size 2) (dict-ref id-map (sub1 size))))
            (deg (/ pi 2)))
       (casc
        ,(mcz deg 2 mcz-map-1)
        ,(decompose-mcx (sub1 size) id-map)
        ,(mcz (- deg) 2 mcz-map-1)
        ,(decompose-mcx (sub1 size) id-map)
        ,(mcz deg (sub1 size) mcz-map-2))))))

;;; Helper functions for all
(define (name-conflict name)
  (memv name (append builtin-gates rotation-gates)))

(define (collect-defs-from-scirc-side spec)
  (match spec
    (`(let ((,lvar (,gate ,spec))) ,body)
     (set-union (collect-defs-from-gate gate)
                (collect-defs-from-scirc-side spec)
                (collect-defs-from-scirc-side body)))
    (`(,s) (collect-defs-from-scirc-side s))
    (`(,a . ,d)
     (set-union (collect-defs-from-scirc-side a)
                (collect-defs-from-scirc-side d)))
    (_ (set))))

(define (collect-from-scirc-spec spec)
  (foldl (λ (p r) (set-union (collect-defs-from-scirc-side (cadr p)) r))
         (set)
         spec))

(define (collect-defs-from-spec spec)
  (match spec
    (`(,gate ,_ ...)
     (collect-defs-from-gate gate))))

(define (collect-defs-from-specs specs)
  (foldl (λ (spec r) (set-union (collect-defs-from-spec spec) r))
         (set)
         specs))

(define (collect-defs-from-gate gate)
  (match gate
    ((scircuit name _ spec)
     #:when (not (name-conflict name))
     (set-union (set gate) (collect-from-scirc-spec spec)))
    ((circuit name _ _)
     #:when (memv name builtin-gates)
     (set gate))
    ((circuit name 1 `(,deg))
     #:when (memv name rotation-gates)
     (set (circuit name 1 `(,(rotation-deg deg)))))
    ((circuit name _ spec)
     #:when (not (name-conflict name))
     (set-union (set gate) (collect-defs-from-specs spec)))
    ((unitary name _ _)
     #:when (not (name-conflict name))
     (set gate))
    ((qcircuit name _ _)
     #:when (not (name-conflict name))
     (set gate))))

(define (gate-comp g1 g2)
  (match `(,g1 ,g2)
    (`(,(unitary name1 _ _) ,(unitary name2 _ _)) (symbol<? name1 name2))
    (`(,(unitary _ _ _) ,_) #t)
    (`(,(qcircuit _ _ _) ,(unitary _ _ _)) #f)
    (`(,(qcircuit name1 _ _) ,(qcircuit name2 _ _)) (symbol<? name1 name2))
    (`(,(qcircuit _ _ _) ,_) #t)
    (`(,(circuit _ _ _) ,(unitary _ _ _)) #f)
    (`(,(circuit _ _ _) ,(qcircuit _ _ _)) #f)
    (`(,(circuit name1 _ _) ,(circuit name2 _ _))
     (cond
       ((and (memv name1 builtin-gates) (memv name2 builtin-gates))
        (symbol<? name1 name2))
       ((and (memv name1 builtin-gates)) #t)
       ((memv name2 builtin-gates) #f)
       ((and (memv name1 rotation-gates) (memv name2 rotation-gates))
        (symbol<? name1 name2))
       ((memv name1 rotation-gates) #t)
       ((memv name2 rotation-gates) #f)
       (else (symbol<? name1 name2))))
    (`(,(circuit _ _ _) ,_) #t)
    (`(,(scircuit name1 _ _) ,(scircuit name2 _ _)) (symbol<? name1 name2))
    (`(,(scircuit _ _ _) ,_) #f)))

(define (collect-defs gates)
  (let ((all-gates
         (foldl (λ (gate r) (set-union (collect-defs-from-gate gate) r))
                (set)
                gates)))
    (sort (set->list all-gates) gate-comp)))

;;; Compiler to Iso
(define (generate-iso-had name)
  (format
   "~a :: (Unit + Unit) <-> (Unit + Unit)
~a =
{
  left unit <-> [0.707106781188 * left unit + 0.707106781188 * right unit];
  right unit <-> [0.707106781188 * left unit - 0.707106781188 * right unit]
}" name name))

(define (generate-iso-x name)
  (format
   "~a :: (Unit + Unit) <-> (Unit + Unit)
~a = { left unit <-> right unit; right unit <-> left unit }"
   name name))

(define (generate-iso-cx name)
  (format
   "~a :: ((Unit + Unit) x (Unit + Unit)) <-> ((Unit + Unit) x (Unit + Unit))
~a =
{
  <left unit, x>           <-> <left unit, x>;
  <right unit, right unit> <-> <right unit, left unit>;
  <right unit, left unit>  <-> <right unit, right unit>
}"
   name name))

(define (generate-iso-swap name)
  (format
   "~a :: ((Unit + Unit) x (Unit + Unit)) <-> ((Unit + Unit) x (Unit + Unit))
~a = { <x, y> <-> <y, x> }"
   name name))

(define (generate-iso-builtin name)
  (match name
    ('hadamard (generate-iso-had 'Hadamard))
    ('neg (generate-iso-x 'Neg))
    ('cx (generate-iso-cx 'Cx))
    ('swap (generate-iso-swap 'Swap))))

(define (print-iso-scalar num)
  (if (< num 0)
      (format "(~a)" (~r num #:precision 10))
      (~r num #:precision 10)))

(define (generate-iso-rx name deg)
  (let ((c (cos (/ deg 2)))
        (s (sin (/ deg 2))))
    (format
     "~a :: (Unit + Unit) <-> (Unit + Unit)
~a =
{
  left unit  <-> [(~a :+ 0) * left unit + (0 :+ ~a) * right unit];
  right unit <-> [(0 :+ ~a) * left unit + (~a :+ 0) * right unit]
}"
     name name
     (print-iso-scalar c) (print-iso-scalar (- s))
     (print-iso-scalar (- s)) (print-iso-scalar c))))

(define (generate-iso-ry name deg)
  (let ((c (cos (/ deg 2)))
        (s (sin (/ deg 2))))
    (format
     "~a :: (Unit + Unit) <-> (Unit + Unit)
~a =
{
  left unit  <-> [(~a :+ 0) * left unit + (~a :+ 0) * right unit];
  right unit <-> [(~a :+ 0) * left unit + (~a :+ 0) * right unit]
}"
     name name
     (print-iso-scalar c) (print-iso-scalar (- s))
     (print-iso-scalar s) (print-iso-scalar c))))

(define (generate-iso-rz name deg)
  (let ((c (cos (/ deg 2)))
        (s (sin (/ deg 2))))
    (format
     "~a :: (Unit + Unit) <-> (Unit + Unit)
~a =
{
  left unit  <-> (~a :+ ~a) * left unit;
  right unit <-> (~a :+ ~a) * right unit
}"
     name name
     (print-iso-scalar c) (print-iso-scalar (- s))
     (print-iso-scalar c) (print-iso-scalar s))))

(define (generate-iso-phase name deg)
  (let ((c (cos deg))
        (s (sin deg)))
    (format
     "~a :: (Unit + Unit) <-> (Unit + Unit)
~a =
{
  left unit  <-> left unit;
  right unit <-> (~a :+ ~a) * right unit
}"
     name name
     (print-iso-scalar c) (print-iso-scalar s))))

(define (generate-iso-rotation-name name deg)
  (let ((deg (- deg (* 2 pi (floor (/ deg (* 2 pi) ))))))
    (format "~a~a"
            (generate-iso-name name)
            (list->string
             (filter char-numeric? (string->list (number->string deg)))))))

(define (generate-iso-rotation name deg)
  (match deg
    (`(,val)
     (let ((name^ (generate-iso-rotation-name name val)))
       (match name
         ('rx (generate-iso-rx name^ val))
         ('ry (generate-iso-ry name^ val))
         ('rz (generate-iso-rz name^ val))
         ('phase (generate-iso-phase name^ val)))))))

;;; Name converters.
(define iso-keywords
  '(Int Unit fix in left let mu right unit μ))

(define (new-iso-indent)
  "  ")

(define (incre-iso-indent indent)
  (string-append indent (new-iso-indent)))

(define (safe-iso-name name)
  (let ([str-sym (raw-safe name)])
    (cond
      [(memv str-sym iso-keywords)
       =>
       (λ (_) (string-append "Iso" str-sym))]
      [else str-sym])))

(define (generate-iso-type size)
  (let ((side (join (make-list size "(Unit + Unit)") " × ")))
    (if (eq? size 1)
        (format "~a <-> ~a" side side)
        (format "(~a) <-> (~a)" side side))))

(define (generate-iso-name name)
  (string-titlecase (safe-iso-name name)))

(define (generate-iso-gate-name gate)
  (if (memv (gate-name gate) rotation-gates)
      (generate-iso-rotation-name (gate-name gate) (car (gate-spec gate)))
      (generate-iso-name (gate-name gate))))

(define (generate-iso-circ-type name size)
  (format "~a :: ~a" (generate-iso-name name) (generate-iso-type size)))

(define (generate-iso-vals var ids)
  (let ((vals (join (map (λ (n) (format "~a~a" var n)) ids) ", ")))
    (if (eq? (length ids) 1)
        vals
        (format "<~a>" vals))))

(define (generate-iso-lhs var size)
  (generate-iso-vals var (range size)))

(define (generate-iso-gate var app indent)
  (match app
    (`(,gate ,qids ...)
     (let ((name (generate-iso-gate-name gate))
           (vars (generate-iso-vals var qids)))
       (format "~alet ~a = ~a ~a in\n" indent vars name vars)))))

(define (generate-iso-rhs var size spec indent)
  (define (foo var body spec indent)
    (match spec
      (`() (format "~a~a" indent body))
      (`(,g . ,gs)
       (let ((bind (generate-iso-gate var g indent)))
         (string-append bind
                        (foo var body gs indent))))))
  (let ((body (generate-iso-vals var (range size))))
    (foo var body spec indent)))

(define (generate-iso-circ-body size spec)
  (let* ((var (gensym "var"))
         (lhs (generate-iso-lhs var size))
         (rhs (generate-iso-rhs var size spec (new-iso-indent))))
    (format "~a~a <->\n~a\n" (new-iso-indent) lhs rhs)))

(define (generate-iso-circ name size spec)
  (format "~a = {\n~a\n}" (generate-iso-name name) (generate-iso-circ-body size spec)))

(define (make-iso-qbits size val)
  (let* ((bits (string->list (make-qbits-str size val)))
         (vals (join (map (λ (v)
                            (match v
                              (#\1 "right unit")
                              (#\0 "left unit")))
                       bits)
                     ", ")))
    (if (eq? size 1)
        vals
        (format "<~a>" vals))))

(define (generate-iso-unitary-mapping size mapping indent)
  (match mapping
    (`(,l ,r)
     (let ((lstr (make-iso-qbits size l))
           (rstr (make-iso-qbits size r)))
       (format "~a~a <-> ~a" indent lstr rstr)))))

(define (generate-iso-unitary-body size mapping)
  (join
   (map (λ (mapping) (generate-iso-unitary-mapping size mapping (new-iso-indent))) mapping)
   ";\n"))

(define (generate-iso-unitary name size mapping)
  (format "~a = {\n~a\n}" (generate-iso-name name) (generate-iso-unitary-body size mapping)))

(define ((generate-iso-scirc-side indent) spec)
  (define recur (generate-iso-scirc-side indent))
  (match spec
    (`,x #:when (symbol? x) (symbol->string x))
    (`,x #:when (string? x) x)
    (#t "left unit")
    (#f "right unit")
    ('() "unit")
    (`(let ((,lvar (,gate ,spec))) ,body)
     (let ((lvar (format "~a" lvar)))
       (format "~alet ~a = ~a ~a in\n~a~a"
               indent lvar (generate-iso-gate-name gate) (recur spec)
               indent (recur body))))
    (`(,s) (recur s))
    (`(,a . ,d)
     (let ((l (recur a)))
       (format "<~a, ~a>" l ((generate-iso-scirc-side (+ 2 (string-length l))) d))))))

(define (generate-iso-scirc-pair lhs rhs indent)
  (let ((ls ((generate-iso-scirc-side indent) lhs))
        (rs ((generate-iso-scirc-side indent) rhs)))
    (format "~a~a <->\n~a~a" indent ls indent rs)))

(define (generate-iso-scirc-body size spec)
  (let* ((pairs (map (λ (p) (generate-iso-scirc-pair (car p) (cadr p) (new-iso-indent)))
                     spec)))
    (join pairs ";\n")))

(define (generate-iso-scirc name size spec)
  (format "~a = {\n~a\n}" (generate-iso-name name) (generate-iso-scirc-body size spec)))

(define (generate-iso-def gate)
  (match gate
    ((scircuit name size spec)
     (generate-lines*
      (generate-iso-circ-type name size)
      (generate-iso-scirc name size spec)))
    ((circuit name _ _) #:when (memv name builtin-gates)
     (generate-iso-builtin name))
    ((circuit name 1 spec) #:when (memv name rotation-gates)
     (generate-iso-rotation name spec))
    ((circuit name size spec)
     (generate-lines*
      (generate-iso-circ-type name size)
      (generate-iso-circ name size spec)))
    ((unitary name size mapping)
     (generate-lines*
      (generate-iso-circ-type name size)
      (generate-iso-unitary name size mapping)))
    (_ (error 'generate-iso-def "Unsupported gate type: ~a" gate))))

(define (generate-iso-defs circs)
  (join (map generate-iso-def (collect-defs circs)) "\n\n"))

(define (generate-iso-main gate n)
  (let ((name (generate-iso-gate-name gate))
        (size (gate-size gate)))
    (format "(~a ~a)" name (make-iso-qbits size n))))

(define (generate-iso-prog prog)
  (match prog
    (`(,gate ,n)
     (generate-lines*
      (generate-iso-defs `(,gate))
      ""
      (generate-iso-main gate n)))))

;;; a prog is a list of circuits + a (symbol | application)
(define (generate-iso-source! prog port)
  (display
   (generate-iso-prog prog)
   port))

(define (generate-iso-circ-type/port port name size)
  (fprintf port "~a :: ~a\n" (generate-iso-name name) (generate-iso-type size)))

(define (generate-iso-builtin/port port name)
  (generate-lines*/port port (generate-iso-builtin name)))

(define (generate-iso-rotation/port port name deg)
  (generate-lines*/port port (generate-iso-rotation name deg)))

(define (generate-iso-scirc-side/port port indent spec)
  (define recur (((curry generate-iso-scirc-side/port) port) indent))
  (match spec
    (`,x #:when (symbol? x) (fprintf port "~a" (symbol->string x)))
    (`,x #:when (string? x) (fprintf port "~a" x))
    (#t (fprintf port "left unit"))
    (#f (fprintf port "right unit"))
    ('() (fprintf port "unit"))
    (`(let ((,lvar (,gate ,spec))) ,body)
     (let ((lvar (format "~a" lvar)))
       (fprintf port "~alet ~a = ~a" indent lvar (generate-iso-gate-name gate))
       (recur spec)
       (fprintf port " in\n~a" indent)
       (recur body)))
    (`(,s) (recur s))
    (`(,a . ,d)
     (fprintf "<")
     (recur a)
     (fprintf ",")
     (recur d)
     (fprintf ">"))))

(define (generate-iso-scirc-pair/port port lhs rhs indent)
  (fprintf port indent)
  (generate-iso-scirc-side/port port indent lhs)
  (fprintf port " <->\n~a" indent)
  (generate-iso-scirc-side/port port indent rhs))

(define (generate-iso-scirc-body/port port size specs)
  (let ((started #f))
    (for ((spec specs))
      (when started
        (fprintf port ";\n"))
      (generate-iso-scirc-pair/port port (car spec) (cadr spec) (new-iso-indent))
      (when (not started)
        (set! started #t)))))

(define (generate-iso-lhs/port port var size)
  (fprintf port "~a" (generate-iso-vals var (range size))))

(define (generate-iso-rhs/port port var size spec indent)
  (define (foo var body spec indent)
    (match spec
      (`() (fprintf port "~a~a" indent body))
      (`(,g . ,gs)
       (let ((bind (generate-iso-gate var g indent)))
         (fprintf port "~a" bind)
         (foo var body gs indent)))))
  (let ((body (generate-iso-vals var (range size))))
    (foo var body spec indent)))

(define (generate-iso-unitary-mapping/port port size mapping indent)
  (match mapping
    (`(,l ,r)
     (let ((lstr (make-iso-qbits size l))
           (rstr (make-iso-qbits size r)))
       (fprintf port "~a~a <-> ~a" indent lstr rstr)))))

(define (generate-iso-circ-body/port port size spec)
  (let ((var (gensym "var")))
    (fprintf port (new-iso-indent))
    (generate-iso-lhs/port port var size)
    (fprintf port " <->\n")
    (generate-iso-rhs/port port var size spec (new-iso-indent))
    (fprintf port "\n")))

(define (generate-iso-unitary-body/port port size mapping)
  (let ((started #f))
    (for ((m mapping))
      (when started
        (fprintf port ";\n"))
      (generate-iso-unitary-mapping/port port size m (new-iso-indent))
      (when (not started)
        (set! started #t)))))

(define (generate-iso-scirc/port port name size spec)
  (fprintf port "~a = {\n" (generate-iso-name name))
  (generate-iso-scirc-body/port port size spec)
  (fprintf port "\n}\n"))

(define (generate-iso-circ/port port name size spec)
  (fprintf port "~a = {\n" (generate-iso-name name))
  (generate-iso-circ-body/port port size spec)
  (fprintf port "\n}\n"))

(define (generate-iso-unitary/port port name size mapping)
  (fprintf port "~a = {\n" (generate-iso-name name))
  (generate-iso-unitary-body/port port size mapping)
  (fprintf port "\n}\n"))

(define (generate-iso-def/port port gate)
  (match gate
    ((scircuit name size spec)
     (generate-iso-circ-type/port port name size)
     (generate-iso-scirc/port port name size spec))
    ((circuit name _ _) #:when (memv name builtin-gates)
     (generate-iso-builtin/port port name))
    ((circuit name 1 spec) #:when (memv name rotation-gates)
     (generate-iso-rotation/port port name spec))
    ((circuit name size spec)
     (generate-iso-circ-type/port port name size)
     (generate-iso-circ/port port name size spec))
    ((unitary name size mapping)
     (generate-iso-circ-type/port port name size)
     (generate-iso-unitary/port port name size mapping))
    (_ (error 'generate-iso-def "Unsupported gate type: ~a" gate))))

(define (generate-iso-defs/port port circs)
  (for ((circ (collect-defs circs)))
    (generate-iso-def/port port circ)))

(define (generate-iso-main/port port gate n)
  (let ((name (generate-iso-gate-name gate))
        (size (gate-size gate)))
    (fprintf port "(~a ~a)\n" name (make-iso-qbits size n))))

(define (generate-iso-prog/port port prog)
  (match prog
    (`(,gate ,n)
     (generate-iso-defs/port port `(,gate))
     (generate-iso-main/port port gate n))))

(define (generate-iso-source!/port prog port)
  (generate-iso-prog/port port prog))

(define (to-iso/port prog out-port)
  (generate-iso-source!/port prog out-port))

(define (to-iso prog source-name)
  (when (file-exists? source-name)
    (delete-file source-name))
  (file-writer ((curry to-iso/port) prog) source-name))

;;; compiler to Qiskit
(define qiskit-keywords
  '(False class from or None continue global pass True
    def if raise and del import return as elif
    in try assert else is while async except
    lambda with await finally nonlocal yield break
    for not))

(define generate-qiskit-header
  (λ ()
    "### Install Qiskit, if needed

\"\"\"
!pip install qiskit[visualization]==1.0.2
!pip install qiskit_aer
!pip install qiskit_ibm_runtime
!pip install matplotlib
!pip install numpy
!pip install pylatexenc
!pip install prototype-zne
\"\"\"

import numpy as np
from qiskit import transpile
from qiskit.circuit import QuantumCircuit
from qiskit.circuit.library import UnitaryGate, RXGate, RYGate, RZGate, HGate, CXGate, XGate, PhaseGate, SwapGate
from qiskit.quantum_info import Statevector
from qiskit_aer import Aer, AerSimulator"))

(define (new-python-indent)
  "    ")

(define (safe-qiskit-name name)
  (let ([str-sym (raw-safe name)])
    (cond
      [(memv str-sym qiskit-keywords)
       =>
       (λ (_) (string-append "Qiskit" str-sym))]
      [else str-sym])))

(define (generate-qiskit-name name)
  (string-titlecase (safe-qiskit-name name)))

(define (generate-qiskit-gate-name gate)
  (if (memv (gate-name gate) rotation-gates)
      (generate-qiskit-rotation-name (gate-name gate) (car (gate-spec gate)))
      (generate-qiskit-name (gate-name gate))))

(define (generate-qiskit-rotation-name name deg)
  (let ((deg (- deg (* 2 pi (floor (/ deg (* 2 pi) ))))))
    (format "~a~a"
            (generate-iso-name name)
            (list->string
             (filter char-numeric? (string->list (number->string deg)))))))

(define (generate-qiskit-qbits-strs qbits-strs)
  (join
   (map (λ (qbits-str)
          (format "'~a'" (list->string (reverse (string->list qbits-str)))))
        qbits-strs)
   ", "))

(define (generate-qiskit-builtin name)
  (match name
    ('hadamard
     (format "~a = ~aGate()" (generate-qiskit-name name) 'H))
    ('neg
     (format "~a = ~aGate()" (generate-qiskit-name name) 'X))
    ('cx
     (format "~a = ~aGate()" (generate-qiskit-name name) 'CX))
    ('swap
     (format "~a = ~aGate()" (generate-qiskit-name name) 'Swap))))

(define (generate-qiskit-circ-def name size)
  (format "~a = QuantumCircuit(~a)" (generate-qiskit-name name) size))

(define (generate-qiskit-circ-args size qids)
  (join (map (λ (id) (number->string id)) qids) ", "))

(define ((generate-qiskit-circ-spec name size) spec)
  (match spec
    (`(,gate ,qids ...)
     (match (gate-name gate)
       (`,g (format "~a.append(~a, [~a])" name (generate-qiskit-gate-name gate)
                    (generate-qiskit-circ-args size qids)))))))

(define (generate-qiskit-circ name size spec)
  (map (generate-qiskit-circ-spec (generate-qiskit-name name) size) spec))

(define (generate-qiskit-unitary name size mapping)
  (let ((mat (gensym 'mat))
        (indices (gensym 'indices))
        (ug (gensym 'ug))
        (gate (generate-qiskit-name name)))
    (generate-lines*
     (format "~a = np.zeros((~a, ~a))" mat (expt 2 size) (expt 2 size))
     (format "~a = [~a]" indices (join (map (λ (p) (format "(~a, ~a)" (car p) (cadr p))) mapping) ", "))
     (format "for i, j in ~a:\n~a~a[i, j] = 1" indices (new-python-indent) mat)
     (format "~a = UnitaryGate(~a)" ug mat)
     (format "~a.append(~a, [~a])" gate ug (join (map number->string (range size)) ", ")))))

(define (generate-qiskit-qcirc name size spec)
  (let ((um (gensym 'um))
        (mat (gensym 'mat)))
    (generate-lines*
     (format "~a = ~a" mat spec)
     (format "~a = UnitaryGate(~a)" um mat)
     (format "~a.append(~a, [~a])"
             (generate-qiskit-name name)
             um
             (join (map number->string (range size)) ", ")))))

(define (generate-qiskit-def gate)
  (match gate
    ((qcircuit name size spec)
     (generate-lines*
      (generate-qiskit-circ-def name size)
      (generate-qiskit-qcirc name size spec)))
    ((scircuit name _ _)
     (error 'generate-qiskit-def "Unsupported circuit type: scircuit ~a" name))
    ((circuit name _ _) #:when (memv name builtin-gates)
     (generate-qiskit-builtin name))
    ((circuit name 1 `(,deg)) #:when (memv name rotation-gates)
     (let ((rotation-name (generate-qiskit-rotation-name name deg))
           (lib-name (if (eqv? name 'phase)
                         (symbol->string 'Phase)
                         (string-upcase (symbol->string name)))))
       (format "~a = ~aGate(~a)" rotation-name lib-name deg)))
    ((circuit name size spec)
     (generate-lines*
      (generate-qiskit-circ-def name size)
      (generate-qiskit-circ name size spec)))
    ((unitary name size mapping)
     (generate-lines*
      (generate-qiskit-circ-def name size)
      (generate-qiskit-unitary name size mapping)))))

(define (generate-qiskit-defs circs)
  (join (map generate-qiskit-def (collect-defs circs)) "\n\n"))

(define (generate-qiskit-main gate n)
  (let* ((size (gate-size gate))
         (final (generate-qiskit-name (gensym 'fg))))
    (generate-lines*
     (format "~a = QuantumCircuit(~a, ~a)" final size size)
     (format "~a.initialize('~a', ~a.qubits)"
             final (make-qbits-str size n) final)
     (format "~a.append(~a, ~a.qubits)" final (generate-qiskit-gate-name gate) final)
     (if (eqv? (qiskit-variant) 'amplitude)
         (generate-lines*
          (format "qbit_strings = [~a]"
                  (generate-qiskit-qbits-strs
                   (make-qbits-strs size (amplitude-case-number size (amplitude-default-case-number)))))
          (format "~a.save_amplitudes(qbit_strings, label='amps')" final))
         "")
     (format "simulator = Aer.get_backend('statevector_simulator')")
     (format "simulator.set_option('max_parallel_threads', ~a)" (threads-number))
     (format "~a = transpile(~a, simulator, optimization_level=2)" final final)
     (format "job = simulator.run(~a, shots=1)"
             final)
     (format "result = job.result()")
     (format "print(f'execution time: {result.time_taken}')")
     (match (qiskit-variant)
       ('amplitude
        (generate-lines*
         "state = result.data(0)['amps']"
         "print(state)"))
       ('marginal
        (generate-lines*
         "state = result.get_statevector()"
         (format "qiskit_marginals = np.zeros((~a, 2), dtype='float64')" size)
         (format "for i in range(~a):" size)
         "    qiskit_marginals[i] = state.probabilities(qargs=[i])"
         "print(qiskit_marginals)"))
       ('dense
        (generate-lines*
         "state = result.get_statevector().reverse_qargs()"
         "print(state)"))))))

(define (generate-qiskit-prog prog)
  (match prog
    (`(,gate ,n)
     (generate-lines*
      (generate-qiskit-defs `(,gate))
      ""
      (generate-qiskit-main gate n)))))

(define (generate-qiskit-source! prog port)
  (display
   (generate-lines*
    (generate-qiskit-header) ""
    (generate-qiskit-prog prog))
   port))

(define (generate-qiskit-circ-def/port port name size)
  (fprintf port "~a = QuantumCircuit(~a)\n" (generate-qiskit-name name) size))

(define (generate-qiskit-qcirc/port port name size spec)
  (let ((um (gensym 'um))
        (mat (gensym 'mat)))
    (generate-lines*/port
     port
     (format "~a = ~a" mat spec)
     (format "~a = UnitaryGate(~a)" um mat)
     (format "~a.append(~a, [~a])"
             (generate-qiskit-name name)
             um
             (join (map number->string (range size)) ", ")))))

(define (generate-qiskit-builtin/port port name)
  (match name
    ('hadamard
     (fprintf port "~a = ~aGate()\n" (generate-qiskit-name name) 'H))
    ('neg
     (fprintf port "~a = ~aGate()\n" (generate-qiskit-name name) 'X))
    ('cx
     (fprintf port "~a = ~aGate()\n" (generate-qiskit-name name) 'CX))
    ('swap
     (fprintf port "~a = ~aGate()\n" (generate-qiskit-name name) 'Swap))))

(define (generate-qiskit-circ-spec/port port name size spec)
  (match spec
    (`(,gate ,qids ...)
     (match (gate-name gate)
       (`,g (fprintf
             port
             "~a.append(~a, [~a])\n" name (generate-qiskit-gate-name gate)
             (generate-qiskit-circ-args size qids)))))))

(define (generate-qiskit-circ/port port name size specs)
  (for ((spec specs))
    (generate-qiskit-circ-spec/port port (generate-qiskit-name name) size spec)))

(define (generate-qiskit-unitary/port port name size mapping)
  (let ((mat (gensym 'mat))
        (indices (gensym 'indices))
        (ug (gensym 'ug))
        (gate (generate-qiskit-name name)))
    (generate-lines*/port
     port
     (format "~a = np.zeros((~a, ~a))" mat (expt 2 size) (expt 2 size))
     (format "~a = [~a]" indices (join (map (λ (p) (format "(~a, ~a)" (car p) (cadr p))) mapping) ", "))
     (format "for i, j in ~a:\n~a~a[i, j] = 1" indices (new-python-indent) mat)
     (format "~a = UnitaryGate(~a)" ug mat)
     (format "~a.append(~a, [~a])" gate ug (join (map number->string (range size)) ", ")))))

(define (generate-qiskit-def/port port gate)
  (match gate
    ((qcircuit name size spec)
     (generate-qiskit-circ-def/port port name size)
     (generate-qiskit-qcirc/port port name size spec))
    ((scircuit name _ _)
     (error 'generate-qiskit-def "Unsupported circuit type: scircuit ~a" name))
    ((circuit name _ _)
     #:when (memv name builtin-gates)
     (generate-qiskit-builtin/port port name))
    ((circuit name 1 `(,deg)) #:when (memv name rotation-gates)
     (let ((rotation-name (generate-qiskit-rotation-name name deg))
           (lib-name (if (eqv? name 'phase)
                         (symbol->string 'Phase)
                         (string-upcase (symbol->string name)))))
       (fprintf port "~a = ~aGate(~a)\n" rotation-name lib-name deg)))
    ((circuit name size spec)
     (generate-qiskit-circ-def/port port name size)
     (generate-qiskit-circ/port port name size spec))
    ((unitary name size mapping)
     (generate-qiskit-circ-def/port port name size)
     (generate-qiskit-unitary/port port name size mapping))))

(define (generate-qiskit-defs/port port circs)
  (for ((def (collect-defs circs)))
    (generate-qiskit-def/port port def)))

(define (generate-qiskit-main/port port gate n)
  (let* ((size (gate-size gate))
         (final (generate-qiskit-name (gensym 'fg))))
    (generate-lines*/port
     port
     (format "~a = QuantumCircuit(~a, ~a)" final size size)
     (format "~a.initialize('~a', ~a.qubits)"
             final (make-qbits-str size n) final)
     (format "~a.append(~a, ~a.qubits)" final (generate-qiskit-gate-name gate) final)
     (if (eqv? (qiskit-variant) 'amplitude)
         (generate-lines*
          (format "qbit_strings = [~a]"
                  (generate-qiskit-qbits-strs
                   (make-qbits-strs size (amplitude-case-number size (amplitude-default-case-number)))))
          (format "~a.save_amplitudes(qbit_strings, label='amps')" final))
         "")
     (format "simulator = Aer.get_backend('statevector_simulator')")
     (format "simulator.set_option('max_parallel_threads', ~a)" (threads-number))
     (format "~a = transpile(~a, simulator, optimization_level=2)" final final)
     (format "job = simulator.run(~a, shots=1)"
             final)
     (format "result = job.result()")
     (format "print(f'execution time: {result.time_taken}')")
     (match (qiskit-variant)
       ('amplitude
        (generate-lines*
         "state = result.data(0)['amps']"
         "print(state)"))
       ('marginal
        (generate-lines*
         "state = result.get_statevector()"
         (format "qiskit_marginals = np.zeros((~a, 2), dtype='float64')" size)
         (format "for i in range(~a):" size)
         "    qiskit_marginals[i] = state.probabilities(qargs=[i])"
         "print(qiskit_marginals)"))
       ('dense
        (generate-lines*
         "state = result.get_statevector().reverse_qargs()"
         "print(state)"))))))

(define (generate-qiskit-prog/port port prog)
  (match prog
    (`(,gate ,n)
     (generate-qiskit-defs/port port `(,gate))
     (generate-qiskit-main/port port gate n))))

(define (generate-qiskit-source!/port prog port)
  (generate-lines*/port port (generate-qiskit-header))
  (generate-qiskit-prog/port port prog))

(define (to-qiskit/port prog out-port)
  (generate-qiskit-source!/port prog out-port))

(define (to-qiskit prog source-name)
  (when (file-exists? source-name)
    (delete-file source-name))
  (file-writer ((curry to-qiskit/port) prog) source-name))

;;; compiler to qasm
(define qasm-builtin
  '(CNOT SWAP H Rx Ry Rz X Y Z CPHASE CRk CZ))

(define qasm-keywords
  '(def1 def2))

(define (safe-qasm-name name)
  (let ([str-sym (raw-safe name)])
    (cond
      [(memv str-sym qasm-keywords)
       (string-append "Qasm" str-sym)]
      [else str-sym])))

(define (collect-qasm-defs prog)
  (match prog
    (`(,gate ,_)
     (filter (λ (c)
               (or (unitary? c)
                   (and (circuit? c)
                        (eqv? (circuit-name c) 'phase))))
             (collect-defs `(,gate))))))

(define (generate-qasm-name name)
  (string-upcase (safe-qasm-name name)))

(define (generate-qasm-qids qids id-map)
  (join (map (λ (v) (number->string (dict-ref id-map v))) qids) " "))

(define ((generate-qasm-circ-spec name size id-map) spec)
  (match spec
    (`(,gate ,qids ...)
     #:when (circuit? gate)
     (match (gate-name gate)
       (`hadamard (format "H ~a" (generate-qasm-qids qids id-map)))
       (`neg (format "X ~a" (generate-qasm-qids qids id-map)))
       (`cx (format "CNOT ~a" (generate-qasm-qids qids id-map)))
       (`,g
        #:when (memv g rotation-gates)
        (if (eqv? g 'phase)
            (format "~a ~a" (generate-qiskit-rotation-name g (car (gate-spec gate))) (generate-qasm-qids qids id-map))
            (format "~a ~a ~a" (generate-qasm-name g) (car (gate-spec gate)) (generate-qasm-qids qids id-map))))
       (`,g #:when (memv g qasm-builtin) (format "~a ~a" g (generate-qasm-qids qids id-map)))
       (`,g (generate-qasm-circ g (gate-size gate) (map cons (range (gate-size gate)) qids) (gate-spec gate)))))
    (`(,gate ,qids ...)
     #:when (unitary? gate)
     (let ((name (generate-qasm-name (gate-name gate))))
       (format "~a ~a" name (generate-qasm-qids qids id-map))))
    (`(,gate ,_ ...)
     (error 'generate-qasm-circ-spec "Unsupported application of gate ~a" (gate-name gate)))))

(define (generate-qasm-circ name size id-map spec)
  (map (generate-qasm-circ-spec name size id-map) spec))

(define (generate-qasm-phase-matrix deg)
  (let ((c (cos deg))
        (s (sin deg)))
    (list 1 0 0 (make-rectangular c s))))

(define (generate-qasm-unitary-matrix size mapping)
  (let ((sz (expt 2 size)))
    (flatten
     (map (λ (i)
            (map (λ (j)
                   (if (member (list i j) mapping) 1 0))
                 (range sz)))
          (range sz)))))

(define (generate-qasm-unitary-file size mapping)
  (match size
    (n #:when (or (eqv? n 1) (eqv? n 2))
     (join (map number->string (generate-qasm-unitary-matrix size mapping)) " "))
    (_ (error 'generate-qasm-unitary "QASM only supports 1 or 2 qubits gates! Given ~a" size))))

(define (generate-qasm-phase-file deg)
  (join (map number->string (generate-qasm-phase-matrix deg)) " "))

(define (generate-qasm-unitary-def source-mat)
  (let ((source-name (car source-mat))
        (gate (cdr source-mat)))
    (match gate
      ((unitary name size _)
       (let ((gate (generate-qasm-name name)))
         (match size
           (1 (format "def1 ~a ~a" gate source-name))
           (2 (format "def2 ~a ~a" gate source-name))
           (_ (error 'generate-qasm-unitary "QASM only supports 1 or 2 qubits gates!")))))
      ((circuit 'phase 1 `(,deg))
       (let ((gate (generate-qiskit-rotation-name 'phase deg)))
         (format "def1 ~a ~a" gate source-name))))))

(define (generate-qasm-main gate)
  (match gate
    ((circuit name size spec)
     (generate-qasm-circ name size (map cons (range size) (range size)) spec))
    ((unitary name size _)
     (format "~a ~a" name (join (map number->string (range size)) " ")))
    ((qcircuit _ _ _)
     (error 'generate-qasm-scirc "QASM doesn't support Qiskit circuit!"))
    ((scircuit _ _ _)
     (error 'generate-qasm-scirc "QASM doesn't support ISO circuit!"))
    (`,var #:when (symbol? var) (generate-qasm-name var))))

(define (generate-qasm-initialize size val)
  (let ((bit-str (string->list (make-qbits-str size val))))
    (join (map (λ (v)
                 (format "X ~a" (cdr v)))
               (filter
                (λ (v) (eqv? (car v) #\1))
                (map cons bit-str (range (length bit-str)))))
          "\n")))

(define (generate-qasm-prog prog source-mats)
  (match prog
    (`(,gate ,n)
     (generate-lines*
      (number->string (gate-size gate))
      (map generate-qasm-unitary-def source-mats)
      (generate-qasm-initialize (gate-size gate) n)
      (generate-qasm-main gate)))))

(define (generate-qasm-source! prog source-mats port)
  (display
   (generate-qasm-prog prog source-mats)
   port))

(define (generate-qasm-unitary-def/port port source-name gate)
  (match gate
    ((unitary name size _)
     (let ((gate (generate-qasm-name name)))
       (match size
         (1 (fprintf port "def1 ~a ~a\n" gate source-name))
         (2 (fprintf port "def2 ~a ~a\n" gate source-name))
         (_ (error 'generate-qasm-unitary "QASM only supports 1 or 2 qubits gates!")))))
    ((circuit 'phase 1 `(,deg))
     (let ((gate (generate-qiskit-rotation-name 'phase deg)))
       (fprintf port "def1 ~a ~a\n" gate source-name)))))

(define (generate-qasm-initialize/port port size val)
  (let ((bit-str (string->list (make-qbits-str size val))))
    (for ((q bit-str)
          (i (length bit-str)))
      (when (eqv? q #\1)
        (fprintf port "X ~a\n" i)))))

(define (generate-qasm-circ-spec/port port name size id-map spec)
  (match spec
    (`(,gate ,qids ...)
     #:when (circuit? gate)
     (match (gate-name gate)
       (`hadamard (fprintf port "H ~a\n" (generate-qasm-qids qids id-map)))
       (`neg (fprintf port "X ~a\n" (generate-qasm-qids qids id-map)))
       (`cx (fprintf port "CNOT ~a\n" (generate-qasm-qids qids id-map)))
       (`,g
        #:when (memv g rotation-gates)
        (if (eqv? g 'phase)
            (fprintf port "~a ~a\n"
                     (generate-qiskit-rotation-name g (car (gate-spec gate)))
                     (generate-qasm-qids qids id-map))
            (fprintf port "~a ~a ~a\n"
                     (generate-qasm-name g)
                     (car (gate-spec gate))
                     (generate-qasm-qids qids id-map))))
       (`,g #:when (memv g qasm-builtin)
            (fprintf port "~a ~a\n" g (generate-qasm-qids qids id-map)))
       (`,g
        (generate-qasm-circ-spec*/port
         port g (gate-size gate) (map cons (range (gate-size gate)) qids) (gate-spec gate)))))
    (`(,gate ,qids ...)
     #:when (unitary? gate)
     (let ((name (generate-qasm-name (gate-name gate))))
       (fprintf port "~a ~a\n" name (generate-qasm-qids qids id-map))))
    (`(,gate ,_ ...)
     (error 'generate-qasm-circ-spec "Unsupported application of gate ~a" (gate-name gate)))))

(define (generate-qasm-circ-spec*/port port name size id-map specs)
  (for ((spec specs))
    (generate-qasm-circ-spec/port port name size id-map spec)))

(define (generate-qasm-main/port port gate)
  (match gate
    ((circuit name size spec)
     (generate-qasm-circ-spec*/port port name size (map cons (range size) (range size)) spec))
    ((unitary name size _)
     (fprintf port "~a ~a\n" name (join (map number->string (range size)) " ")))
    ((qcircuit _ _ _)
     (error 'generate-qasm-scirc "QASM doesn't support Qiskit circuit!"))
    ((scircuit _ _ _)
     (error 'generate-qasm-scirc "QASM doesn't support ISO circuit!"))
    (`,var #:when (symbol? var)
     (fprintf port "~a\n" (generate-qasm-name var)))))

(define (generate-qasm-prog/port port prog qasm-defs)
  (match prog
    (`(,gate ,n)
     (generate-lines*/port port (number->string (gate-size gate)))
     (for ((def qasm-defs))
       (generate-qasm-unitary-def/port port (car def) (cdr def)))
     (generate-qasm-initialize/port port (gate-size gate) n)
     (generate-qasm-main/port port gate))))

(define (generate-qasm-source!/port prog qasm-defs port)
  (generate-qasm-prog/port port prog qasm-defs))

(define (generate-qasm-unitary-file! unitary-circ port)
  (match unitary-circ
    ((unitary name size mapping)
     (display (generate-qasm-unitary-file size mapping) port))
    ((circuit 'phase 1 `(,deg))
     (display (generate-qasm-phase-file deg) port))))

(define (generate-qasm-unitary-defs! source-mats port)
  (for-each (λ (c)
              (fprintf port "~a\n" (car c))
              (generate-qasm-unitary-file! (cdr c) port)
              (fprintf port "\n"))
            source-mats))

(define (generate-qasm-measurement prog)
  (match prog
    (`(,gate ,_)
     (join (map (λ (_) "0") (range (gate-size gate))) " "))))

(define (generate-qasm-measurement! prog port)
  (display
   (generate-qasm-measurement prog)
   port))

(define (generate-qasm-simulation! qasm-path measurement-path thread-num contraction output-path port)
  (display
   (generate-lines*
    (format ">int threads ~a" thread-num)
    (format ">string qasm ~a" qasm-path)
    (format ">string measurement ~a" measurement-path)
    (format ">string contractmethod ~a" contraction)
    (format ">string outputpath ~a" output-path))
   port))

(define (to-qasm/port prog out-port)
  (let ((source-mats (collect-unitary-defs prog "stdout")))
    (display "unitary defs:\n" out-port)
    (generate-qasm-unitary-defs! source-mats out-port)
    (display "\nqasm:\n" out-port)
    (generate-qasm-source!/port prog source-mats out-port)
    (display "\nmeasurement:\n" out-port)
    (generate-qasm-measurement! prog out-port)
    (display "\nsimulation:\n" out-port)
    (generate-qasm-simulation! "<test-qasm>" "<test-measurement>" "8" "simple-stoch" "<test-out>" out-port)))

;;; Collect all unitary definitions and put them into a list of (file-name prog) pairs..
(define (collect-unitary-defs prog source-name)
  (map (λ (c)
         (cons
          (match c
            ((unitary name _ _)
             (build-path source-name (string-append (symbol->string (unitary-name c)) ".def")))
            ((circuit 'phase 1 `(,deg))
             (build-path source-name (string-append (generate-qiskit-rotation-name 'phase deg) ".def"))))
          c))
       (collect-qasm-defs prog)))

(define (to-qasm prog source-name)
  (let ((qasm-name (build-path (string-append source-name ".qasm")))
        (meas-name (build-path (string-append source-name ".meas")))
        (sim-name (build-path (string-append source-name ".sim")))
        (mat-defs (collect-unitary-defs prog source-name))
        (out-name (build-path (string-append source-name ".out"))))
    (for-each
     (λ (name)
       (when (file-exists? name)
         (delete-file name)))
     (append `(,qasm-name ,meas-name ,sim-name) (map car mat-defs)))
    ;; generate all unitary defines
    (unless (directory-exists? source-name)
      (make-directory source-name))
    (for-each
     (λ (u)
       (file-writer ((curry generate-qasm-unitary-file!) (cdr u)) (car u)))
     mat-defs)
    ;; generate the qasm
    (file-writer ((curry generate-qasm-source!/port) prog mat-defs) qasm-name)
    ;; generate the measurement
    (file-writer ((curry generate-qasm-measurement!) prog) meas-name)
    ;; generate the instruction
    (file-writer ((curry generate-qasm-simulation!)
                  qasm-name meas-name (threads-number) "simple-stoch" out-name)
                 sim-name)))

;;; compiler to Cirq
(define cirq-builtin
  '(CNOT SWAP H X Y Z))

(define cirq-keywords
  '(False class from or None continue global pass True
    def if raise and del import return as elif
    in try assert else is while async except
    lambda with await finally nonlocal yield break
    for not))

(define (generate-cirq-header)
  "### Install Cirq, if needed

\"\"\"
!pip install numpy
!pip install cirq --quiet
!pip install qsimcirq --quiet
\"\"\"

import numpy as np
import cirq
import qsimcirq")

(define (safe-cirq-name name)
  (let ([str-sym (raw-safe name)])
    (cond
      [(memv str-sym cirq-keywords)
       =>
       (λ (_) (string-append "Cirq" str-sym))]
      [else str-sym])))

(define (generate-cirq-name name)
  (string-titlecase (safe-cirq-name name)))

(define (generate-cirq-qbits-strs qbits-strs)
  (join
   (map (λ (qbits-str) (format "0b~a" qbits-str)) qbits-strs)
   ", "))

(define (generate-cirq-circ-append circ-name op-name qids-name qids)
  (format "~a.append(~a(~a))"
          circ-name
          op-name
          (join (map (λ (id) (format "~a[~a]" qids-name (number->string id))) qids) ", ")))

(define ((generate-cirq-circ-spec circ-name qids-name) spec)
  (match spec
    (`(,(unitary name _ _) ,qids ...)
     (generate-cirq-circ-append circ-name (format "~a.on" (generate-cirq-name name)) qids-name qids))
    (`(,gate ,qids ...)
     (match (gate-name gate)
       (`hadamard
        (generate-cirq-circ-append circ-name "cirq.H" qids-name qids))
       (`neg
        (generate-cirq-circ-append circ-name "cirq.X" qids-name qids))
       (`cx
        (generate-cirq-circ-append circ-name "cirq.CX" qids-name qids))
       (`swap
        (generate-cirq-circ-append circ-name "cirq.SWAP" qids-name qids))
       (`,g #:when (memv g rotation-gates)
        (generate-cirq-circ-append
         circ-name
         (format "~a.on" (generate-qiskit-rotation-name g (car (gate-spec gate))))
         qids-name qids))
       (`,g #:when (memv g cirq-builtin)
        (generate-cirq-circ-append circ-name (format "cirq.~a" (generate-cirq-name g)) qids-name qids))
       (`,g
        (join (map (generate-cirq-circ-spec circ-name qids-name) (gate-spec gate)) "\n"))))))

(define (generate-cirq-class name size array)
  (format
   "class ~a(cirq.Gate):
    def __init__(self):
        super(~a, self)

    def _num_qubits_(self):
        return ~a

    def _unitary_(self):
        return ~a

    def _circuit_diagram_info_(self, args):
        return \"~a\""
   name name size array name))

(define (generate-cirq-phase-def gate)
  (match gate
    ((circuit 'phase 1 `(,deg))
     (let* ((mat (gensym 'mat))
            (name (generate-qiskit-rotation-name 'phase deg))
            (class-name (string-append "Cls" name)))
       (generate-lines*
        (format "~a = np.asarray([[1,0],[0,np.exp(~a * 1j)]])" mat deg)
        (generate-cirq-class class-name 1 mat)
        (format "~a = ~a()" name class-name))))))

(define (generate-cirq-def gate)
  (match gate
    ((unitary _ _ _)
     (generate-cirq-unitary-def gate))
    ((circuit name 1 `(,deg))
     #:when (memv name rotation-gates)
     (if (eqv? name 'phase)
         (generate-cirq-phase-def gate)
         (format "~a = cirq.~a(rads=~a)" (generate-qiskit-rotation-name name deg) name deg)))
    ((circuit _ _ _) "")
    (_ (error 'generate-cirq-def "Unsupported circuit type: ~a" gate))))

(define (generate-cirq-unitary-def gate)
  (match gate
    ((unitary name size mapping)
     (let* ((mat (gensym 'mat))
            (indices (gensym 'indices))
            (name (generate-cirq-name name))
            (class-name (string-append "Cls" name)))
       (generate-lines*
        (format "~a = np.zeros((~a, ~a))" mat (expt 2 size) (expt 2 size))
        (format "~a = [~a]" indices (join (map (λ (p) (format "(~a, ~a)" (car p) (cadr p))) mapping) ", "))
        (format "for i, j in ~a:\n~a~a[i, j] = 1" indices (new-python-indent) mat)
        ""
        (generate-cirq-class class-name size mat)
        (format "~a = ~a()" name class-name))))))

(define (generate-cirq-defs circs)
  (join (map generate-cirq-def (collect-defs circs)) "\n\n"))

(define (generate-cirq-initialize circ-name qbits size val)
  (generate-lines*
   (format "~a = cirq.LineQubit.range(~a)" qbits size)
   (let ((bit-str (string->list (make-qbits-str size val))))
     (join (map (λ (v)
                  (format "~a.append(cirq.X(~a[~a]))" circ-name qbits (cdr v)))
                (filter
                 (λ (v) (eqv? (car v) #\1))
                 (map cons bit-str (range (length bit-str)))))
           "\n"))))

(define (generate-cirq-main-spec circ-name gate qbits)
  (match gate
    ((circuit name 1 `(,deg))
     #:when (memv name rotation-gates)
     (let ((op-name (generate-qiskit-rotation-name name deg)))
       (generate-cirq-circ-append circ-name op-name qbits (range 1))) "")
    ((circuit name size spec)
     (join (map (generate-cirq-circ-spec circ-name qbits) spec) "\n"))
    ((unitary name size _)
     (generate-cirq-circ-append circ-name (format "~a().on" (generate-cirq-name name)) qbits (range size)))
    ((qcircuit _ _ _)
     (error 'generate-qasm-scirc "Cirq doesn't support Qiskit circuit!"))
    ((scircuit _ _ _)
     (error 'generate-qasm-scirc "Cirq doesn't support ISO circuit!"))))

(define (generate-cirq-execution circ-name qbits size)
  (generate-lines*
   (format "qsim_options = qsimcirq.QSimOptions(cpu_threads=~a)" (threads-number))
   "qsim_simulator = qsimcirq.QSimSimulator(qsim_options=qsim_options)"
   (match (qsim-variant)
     ('amplitude
      (generate-lines*
       (format "qbit_strings = [~a]"
               (generate-cirq-qbits-strs
                (make-qbits-strs size (amplitude-case-number size (amplitude-default-case-number)))))
       (format "qsim_results = qsim_simulator.compute_amplitudes(program=~a, bitstrings=qbit_strings, qubit_order=~a)"
               circ-name qbits)
       "if len(qsim_results) != len(qbit_strings):"
       "    raise RuntimeError(f'qsim returned {len(qsim_results)} amplitudes; expected {len(qbit_strings)}')"
       "print(qsim_results)"))
     ('marginal
      (generate-lines*
       (format "qsim_results = qsim_simulator.simulate(~a, qubit_order=~a)" circ-name qbits)
       (format "qsim_probabilities = np.abs(qsim_results.final_state_vector.reshape((2,) * len(~a)))" qbits)
       "np.square(qsim_probabilities, out=qsim_probabilities)"
       (format "qsim_marginals = np.zeros((len(~a), 2), dtype='float64')" qbits)
       (format "qsim_indices = list(range(len(~a)))" qbits)
       (format "for i in range(len(~a)):" qbits)
       "    qsim_marginals[i] = np.einsum(qsim_probabilities, qsim_indices, [i], dtype='float64')"
       "print(qsim_marginals)"))
     ('dense
      (generate-lines*
       (format "qsim_results = qsim_simulator.simulate(~a, qubit_order=~a)" circ-name qbits)
       "print(qsim_results)")))))

(define (generate-cirq-main gate initials)
  (let* ((name (generate-cirq-name (gensym (gate-name gate))))
         (size (gate-size gate))
         (qbits (gensym 'q)))
    (generate-lines*
     (format "~a = cirq.Circuit()" name)
     (generate-cirq-initialize name qbits size initials)
     (generate-cirq-main-spec name gate qbits)
     (generate-cirq-execution name qbits size))))

(define (generate-cirq-prog prog)
  (match prog
    (`(,gate ,n)
     (generate-lines*
      (generate-cirq-defs `(,gate))
      ""
      (generate-cirq-main gate n)))))

(define (generate-cirq-circ-append/port port circ-name op-name qids-name qids)
  (fprintf port
           "~a.append(~a(~a))\n"
           circ-name
           op-name
           (join (map (λ (id) (format "~a[~a]" qids-name (number->string id))) qids) ", ")))

(define (generate-cirq-circ-spec/port port circ-name qids-name spec)
  (match spec
    (`(,(unitary name _ _) ,qids ...)
     (generate-cirq-circ-append/port port circ-name (format "~a.on" (generate-cirq-name name)) qids-name qids))
    (`(,gate ,qids ...)
     (match (gate-name gate)
       (`hadamard
        (generate-cirq-circ-append/port port circ-name "cirq.H" qids-name qids))
       (`neg
        (generate-cirq-circ-append/port port circ-name "cirq.X" qids-name qids))
       (`cx
        (generate-cirq-circ-append/port port circ-name "cirq.CX" qids-name qids))
       (`swap
        (generate-cirq-circ-append/port port circ-name "cirq.SWAP" qids-name qids))
       (`,g #:when (memv g rotation-gates)
        (generate-cirq-circ-append/port
         port
         circ-name
         (format "~a.on" (generate-qiskit-rotation-name g (car (gate-spec gate))))
         qids-name qids))
       (`,g #:when (memv g cirq-builtin)
        (generate-cirq-circ-append/port port circ-name (format "cirq.~a" (generate-cirq-name g)) qids-name qids))
       (`,g
        (generate-cirq-circ-spec*/port port circ-name qids-name (gate-spec gate)))))))

(define (generate-cirq-circ-spec*/port port circ-name qids-name specs)
  (for ((spec specs))
    (generate-cirq-circ-spec/port port circ-name qids-name spec)))

(define (generate-cirq-unitary-def/port port gate)
  (match gate
    ((unitary name size mapping)
     (let* ((mat (gensym 'mat))
            (indices (gensym 'indices))
            (name (generate-cirq-name name))
            (class-name (string-append "Cls" name)))
       (generate-lines*/port
        port
        (format "~a = np.zeros((~a, ~a))" mat (expt 2 size) (expt 2 size))
        (format "~a = [~a]" indices (join (map (λ (p) (format "(~a, ~a)" (car p) (cadr p))) mapping) ", "))
        (format "for i, j in ~a:\n~a~a[i, j] = 1" indices (new-python-indent) mat)
        ""
        (generate-cirq-class class-name size mat)
        (format "~a = ~a()" name class-name))))))

(define (generate-cirq-phase-def/port port gate)
  (match gate
    ((circuit 'phase 1 `(,deg))
     (let* ((mat (gensym 'mat))
            (name (generate-qiskit-rotation-name 'phase deg))
            (class-name (string-append "Cls" name)))
       (generate-lines*/port
        port
        (format "~a = np.asarray([[1,0],[0,np.exp(~a * 1j)]])" mat deg)
        (generate-cirq-class class-name 1 mat)
        ""
        (format "~a = ~a()" name class-name))))))

(define (generate-cirq-def/port port gate)
  (match gate
    ((unitary _ _ _)
     (generate-cirq-unitary-def/port port gate))
    ((circuit name 1 `(,deg))
     #:when (memv name rotation-gates)
     (if (eqv? name 'phase)
         (generate-cirq-phase-def/port port gate)
         (fprintf port
                  "~a = cirq.~a(rads=~a)\n"
                  (generate-qiskit-rotation-name name deg)
                  name deg)))
    ((circuit _ _ _) (write-string "" port))
    (_ (error 'generate-cirq-def "Unsupported circuit type: ~a" gate))))

(define (generate-cirq-defs/port port circs)
  (for ((def (collect-defs circs)))
    (generate-cirq-def/port port def)))

(define (generate-cirq-initialize/port port circ-name qbits size val)
  (fprintf port "~a = cirq.LineQubit.range(~a)\n" qbits size)
  (let ((bit-str (string->list (make-qbits-str size val))))
    (for ((q bit-str)
          (i (length bit-str)))
      (when (eqv? q #\1)
        (fprintf port "~a.append(cirq.X(~a[~a]))\n" circ-name qbits i)))))

(define (generate-cirq-execution/port port circ-name qbits size)
  (generate-lines*/port
   port
   (format "qsim_options = qsimcirq.QSimOptions(cpu_threads=~a)" (threads-number))
   "qsim_simulator = qsimcirq.QSimSimulator(qsim_options=qsim_options)"
   (match (qsim-variant)
     ('amplitude
      (generate-lines*
       (format "qbit_strings = [~a]"
               (generate-cirq-qbits-strs
                (make-qbits-strs size (amplitude-case-number size (amplitude-default-case-number)))))
       (format "qsim_results = qsim_simulator.compute_amplitudes(program=~a, bitstrings=qbit_strings, qubit_order=~a)"
               circ-name qbits)
       "if len(qsim_results) != len(qbit_strings):"
       "    raise RuntimeError(f'qsim returned {len(qsim_results)} amplitudes; expected {len(qbit_strings)}')"
       "print(qsim_results)"))
     ('marginal
      (generate-lines*
       (format "qsim_results = qsim_simulator.simulate(~a, qubit_order=~a)" circ-name qbits)
       (format "qsim_probabilities = np.abs(qsim_results.final_state_vector.reshape((2,) * len(~a)))" qbits)
       "np.square(qsim_probabilities, out=qsim_probabilities)"
       (format "qsim_marginals = np.zeros((len(~a), 2), dtype='float64')" qbits)
       (format "qsim_indices = list(range(len(~a)))" qbits)
       (format "for i in range(len(~a)):" qbits)
       "    qsim_marginals[i] = np.einsum(qsim_probabilities, qsim_indices, [i], dtype='float64')"
       "print(qsim_marginals)"))
     ('dense
      (generate-lines*
       (format "qsim_results = qsim_simulator.simulate(~a, qubit_order=~a)" circ-name qbits)
       "print(qsim_results)")))))

(define (generate-cirq-main-spec/port port circ-name gate qbits)
  (match gate
    ((circuit name 1 `(,deg))
     #:when (memv name rotation-gates)
     (let ((op-name (generate-qiskit-rotation-name name deg)))
       (generate-cirq-circ-append/port port circ-name op-name qbits (range 1))))
    ((circuit name size spec)
     (generate-cirq-circ-spec*/port port circ-name qbits spec))
    ((unitary name size _)
     (generate-cirq-circ-append/port port circ-name (format "~a().on" (generate-cirq-name name)) qbits (range size)))
    ((qcircuit _ _ _)
     (error 'generate-qasm-scirc "Cirq doesn't support Qiskit circuit!"))
    ((scircuit _ _ _)
     (error 'generate-qasm-scirc "Cirq doesn't support ISO circuit!"))))

(define (generate-cirq-main/port port gate initials)
  (let* ((name (generate-cirq-name (gensym (gate-name gate))))
         (size (gate-size gate))
         (qbits (gensym 'q)))
    (generate-lines*/port port (format "~a = cirq.Circuit()" name))
    (generate-cirq-initialize/port port name qbits size initials)
    (generate-cirq-main-spec/port port name gate qbits)
    (generate-cirq-execution/port port name qbits size)))

(define (generate-cirq-prog/port port prog)
  (match prog
    (`(,gate ,n)
     (generate-cirq-defs/port port `(,gate))
     (generate-cirq-main/port port gate n))))

(define (generate-cirq-source!/port prog port)
  (generate-lines*/port port (generate-cirq-header))
  (generate-cirq-prog/port port prog))

(define (generate-cirq-source! prog port)
  (display
   (generate-lines*
    (generate-cirq-header) ""
    (generate-cirq-prog prog))
   port))

(define (to-cirq/port prog out-port)
  (generate-cirq-source!/port prog out-port))

(define (to-cirq prog source-name)
  (when (file-exists? source-name)
    (delete-file source-name))
  (file-writer ((curry to-cirq/port) prog) source-name))

;;; compiler to quimb
(define quimb-builtin
  '(CNOT SWAP H X Y Z))

(define quimb-keywords
  '(False class from or None continue global pass True
    def if raise and del import return as elif
    in try assert else is while async except
    lambda with await finally nonlocal yield break
    for not))

(define (generate-quimb-header)
  (format
   "### Install Quimb, if needed

\"\"\"
!pip install quimb autoray cotengra
\"\"\"

import os

os.environ[\"MKL_NUM_THREADS\"] = \"~a\"
os.environ[\"OMP_NUM_THREADS\"] = \"~a\"
os.environ[\"NUMBA_NUM_THREADS\"] = \"~a\"

import numpy as np
import quimb as qu
import quimb.tensor as qtn"
   (threads-number)
   (threads-number)
   (threads-number)))

(define (safe-quimb-name name)
  (let ([str-sym (raw-safe name)])
    (cond
      [(memv str-sym quimb-keywords)
       =>
       (λ (_) (string-append "Qtn" str-sym))]
      [else str-sym])))

(define (generate-quimb-name name)
  (string-titlecase (safe-quimb-name name)))

(define (generate-quimb-qbits-strs qbits-strs)
  (join
   (map (λ (qbits-str) (format "'~a'" qbits-str)) qbits-strs)
   ", "))

(define (generate-quimb-circ-append/port port circ-name op-name qids-name qids)
  (fprintf port
           "~a.apply_gate(~a, ~a)\n"
           circ-name
           op-name
           (join (map (λ (id) (format "~a" (number->string id))) qids) ", ")))

(define (generate-quimb-unitary-def/port port gate)
  (match gate
    ((unitary name size mapping)
     (let* ((mat (gensym 'mat))
            (indices (gensym 'indices))
            (name (generate-quimb-name name)))
       (generate-lines*/port
        port
        (format "~a = np.zeros((~a, ~a))" name (expt 2 size) (expt 2 size))
        (format "~a = [~a]" indices (join (map (λ (p) (format "(~a, ~a)" (car p) (cadr p))) mapping) ", "))
        (format "for i, j in ~a:\n~a~a[i, j] = 1" indices (new-python-indent) name))))))

(define (generate-quimb-phase-def/port port gate)
  (match gate
    ((circuit 'phase 1 `(,deg))
     (let* ((name (generate-qiskit-rotation-name 'phase deg)))
       (generate-lines*/port port (format "~a = qu.phase_gate(~a)" name deg))))))

(define (generate-quimb-def/port port gate)
  (match gate
    ((unitary _ _ _)
     (generate-quimb-unitary-def/port port gate))
    ((circuit name 1 `(,deg))
     #:when (memv name rotation-gates)
     (if (eqv? name 'phase)
         (generate-quimb-phase-def/port port gate)
         (fprintf port
                  "~a = qu.~a(~a)\n"
                  (generate-qiskit-rotation-name name deg)
                  (generate-iso-name name) deg)))
    ((circuit _ _ _) (fprintf port "\n"))
    (_ (error 'generate-quimb-def "Unsupported circuit type: ~a" gate))))

(define (generate-quimb-defs/port port circs)
  (for ((def (collect-defs circs)))
    (generate-quimb-def/port port def)))

(define (generate-quimb-initialize/port port circ-name qbits size val)
  (let ((bit-str (string->list (make-qbits-str size val))))
    (for ((q bit-str)
          (i (length bit-str)))
      (when (eqv? q #\1)
        (generate-quimb-circ-append/port port circ-name "'X'" qbits `(,i))))))

(define (generate-quimb-circ-spec/port port circ-name qids-name spec)
  (match spec
    (`(,(unitary name _ _) ,qids ...)
     (generate-quimb-circ-append/port port circ-name (generate-quimb-name name) qids-name qids))
    (`(,gate ,qids ...)
     (match (gate-name gate)
       (`hadamard
        (generate-quimb-circ-append/port port circ-name "'H'" qids-name qids))
       (`neg
        (generate-quimb-circ-append/port port circ-name "'X'" qids-name qids))
       (`cx
        (generate-quimb-circ-append/port port circ-name "'CX'" qids-name qids))
       (`swap
        (generate-quimb-circ-append/port port circ-name "'SWAP'" qids-name qids))
       (`,g #:when (memv g rotation-gates)
        (generate-quimb-circ-append/port
         port
         circ-name
         (generate-qiskit-rotation-name g (car (gate-spec gate)))
         qids-name qids))
       (`,g #:when (memv g quimb-builtin)
        (generate-quimb-circ-append/port port circ-name (format "'~a'" (generate-quimb-name g)) qids-name qids))
       (`,g
        (generate-quimb-circ-spec*/port port circ-name qids-name (gate-spec gate)))))))

(define (generate-quimb-circ-spec*/port port circ-name qids-name specs)
  (for ((spec specs))
    (generate-quimb-circ-spec/port port circ-name qids-name spec)))

(define (generate-quimb-main-spec/port port circ-name gate qbits)
  (match gate
    ((circuit name 1 `(,deg))
     #:when (memv name rotation-gates)
     (let ((op-name (generate-qiskit-rotation-name name deg)))
       (generate-quimb-circ-append/port port circ-name op-name qbits (range 1))))
    ((circuit name size spec)
     (generate-quimb-circ-spec*/port port circ-name qbits spec))
    ((unitary name size _)
     (generate-quimb-circ-append/port port circ-name (generate-quimb-name name) qbits (range size)))
    ((qcircuit _ _ _)
     (error 'generate-qasm-scirc "Quimb doesn't support Qiskit circuit!"))
    ((scircuit _ _ _)
     (error 'generate-qasm-scirc "Quimb doesn't support ISO circuit!"))))

(define (generate-quimb-execution/port port circ-name size)
  (match (quimb-variant)
    (`(,_ . amplitude)
     (generate-lines*/port
      port
      (format "qbit_strings = [~a]"
              (generate-quimb-qbits-strs
               (make-qbits-strs size (amplitude-case-number size (amplitude-default-case-number)))))
      (format "quimb_results = np.zeros((~a,), dtype='complex128')"
              (amplitude-case-number size (amplitude-default-case-number)))
      "for i, qbit_string in enumerate(qbit_strings):"
      (format "    quimb_results[i] = ~a.amplitude(qbit_string, dtype='complex128')" circ-name)
      "print(quimb_results)"))
    (`(,_ . marginal)
     (generate-lines*/port
      port
      (format "quimb_results = np.zeros((~a, 2), dtype='float64')" size)
      (format "for i in range(~a):" size)
      (format "    quimb_results[i] = ~a.compute_marginal([i], dtype='float64')" circ-name)
      "print(quimb_results)"))
    (`(circuit . ,_)
     (generate-lines*/port
      port
      (format "quimb_results = ~a.to_dense(simplify_sequence='ADCRS', optimize='auto-hq', dtype='complex128')"
              circ-name)
      (format "print(quimb_results)")))
    (`(,_ . dense)
     (generate-lines*/port
      port
      (format "quimb_results = ~a.psi.to_dense()" circ-name)
      "print(quimb_results)"))
    (`(,_ . compact)
     (generate-lines*/port
      port
      (format "print(~a.psi)" circ-name)))))

(define (generate-quimb-circ-variant/port port variant name size)
  (match variant
    ('circuit (generate-lines*/port port (format "~a = qtn.Circuit(~a, dtype='complex128')" name size) "\n"))
    ('circuit-mps (generate-lines*/port port (format "~a = qtn.CircuitMPS(~a, cutoff=0.0, max_bond=None, dtype='complex128')" name size) "\n"))
    ('circuit-perm-mps (generate-lines*/port port (format "~a = qtn.CircuitPermMPS(~a, cutoff=0.0, max_bond=None, dtype='complex128')" name size) "\n"))))

(define (generate-quimb-main/port port gate initials)
  (let* ((name (generate-quimb-name (gensym (gate-name gate))))
         (size (gate-size gate))
         (qbits (gensym 'q)))
    (generate-quimb-circ-variant/port port (car (quimb-variant)) name size)
    (generate-quimb-initialize/port port name qbits size initials)
    (generate-quimb-main-spec/port port name gate qbits)
    (generate-quimb-execution/port port name size)))

(define (generate-quimb-prog/port port prog)
  (match prog
    (`(,gate ,n)
     (generate-quimb-defs/port port `(,gate))
     (generate-quimb-main/port port gate n))))

(define (generate-quimb-source! prog port)
  (generate-lines*/port port (generate-quimb-header))
  (generate-quimb-prog/port port prog))

(define (to-quimb/port prog out-port)
  (generate-quimb-source! prog out-port))

(define (to-quimb prog source-name)
  (when (file-exists? source-name)
    (delete-file source-name))
  (file-writer ((curry to-quimb/port) prog) source-name))

(define (count-spec spec)
  (match spec
    (`(,(unitary name _ _) ,qids ...) 1)
    (`(,gate ,qids ...)
     (match (gate-name gate)
       (`,g #:when (memv g rotation-gates) 1)
       (`,g #:when (memv g builtin-gates) 1)
       (`,g (count-circ-spec (gate-spec gate)))))))

(define (count-circ-spec specs)
  (foldl (λ (spec c) (+ (count-spec spec) c)) 0 specs))

(define (count-gate gate)
  (match gate
    ((circuit name 1 `(,deg)) 1)
    ((circuit name size spec)
     (count-circ-spec spec))
    ((unitary name size _) 1)
    ((qcircuit _ _ _) 1)
    ((scircuit _ _ spec)
     (error 'count-gates "Counting gate size for scircuit is not supported!"))))

(define (count-initilize size val)
  (let ((bit-str (string->list (make-qbits-str size val))))
    (count (λ (e) (eq? e #\1)) bit-str)))

(define (count-gates prog)
  (match prog
    (`(,gate ,n)
     (let ((size (gate-size gate)))
       (cons size (count-gate gate))))))
