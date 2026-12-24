/*
 *  Copyright (c) 2018-2022, Martin Blicha <martin.blicha@gmail.com>
 *
 *  SPDX-License-Identifier: MIT
 */

#ifndef OPENSMT_TABLEAU_H
#define OPENSMT_TABLEAU_H

#include "LAVar.h"

#include <common/numbers/FastInteger.h>
#include <common/numbers/Real.h>
#include <common/polynomials/Polynomial.h>

#include <algorithm>
#include <functional>
#include <memory>
#include <set>
#include <unordered_map>
#include <vector>

namespace opensmt {
class Tableau {
public:
    class Column {
    public:
        using iterator_t = std::vector<LVRef>::iterator;
        using const_iterator_t = std::vector<LVRef>::const_iterator;

        void addRow(LVRef row) { rows.push_back(row); }

        void removeRow(LVRef row) {
            auto beg = rows.rbegin();
            auto it = std::find(beg, rows.rend(), row);
            assert(it != rows.rend());
            std::iter_swap(it, beg);
            rows.pop_back();
        }

        void clear() { rows.clear(); }

        bool empty() const { return rows.empty(); }

        unsigned int size() const { return rows.size(); }

        iterator_t begin() { return rows.begin(); }
        iterator_t end() { return rows.end(); }

        const_iterator_t begin() const { return rows.cbegin(); }
        const_iterator_t end() const { return rows.cend(); }

        const_iterator_t find(LVRef row) const { return std::find(begin(), end(), row); }

    private:
        std::vector<LVRef> rows;
    };

    using Polynomial = PolynomialT<LVRef>;

    // A fraction-free row: the basic variable equals (sum of coeff * var) / den, where the coefficients are integers,
    // den > 0, and the greatest common divisor of all the coefficients and den is 1.
    // Compared to rational coefficients, it avoids normalizing each coefficient separately (a gcd per operation).
    class Row {
    public:
        struct Term {
            LVRef var;
            FastInteger coeff;
        };
        using terms_t = std::vector<Term>; // Terms are ordered by variable id

        Row() = default;
        explicit Row(Polynomial const & poly);

        FastInteger const & getDen() const { return den; }
        // The rational coefficient of the term
        Real getCoeff(Term const & term) const;
        Real getCoeff(LVRef var) const;

        std::size_t size() const { return terms.size(); }
        bool contains(LVRef var) const { return findTermForVar(var) != terms.end(); }

        terms_t::const_iterator begin() const { return terms.cbegin(); }
        terms_t::const_iterator end() const { return terms.cend(); }

    private:
        friend class Tableau;

        terms_t::const_iterator findTermForVar(LVRef var) const;
        terms_t::iterator findTermForVar(LVRef var);
        FastInteger removeVar(LVRef var);
        // Divides the coefficients and den by their greatest common divisor
        void reduce();
        // debug
        bool isWellFormed() const;

        terms_t terms;
        FastInteger den{1};
    };

    // using column_t = std::unordered_set<LVRef, LVRefHash>;
    using column_t = Column;
    using rows_t = std::vector<std::unique_ptr<Row>>;

    void newNonbasicVar(LVRef v);
    void nonbasicVar(LVRef v);
    void newRow(LVRef v, std::unique_ptr<Polynomial> poly);
    std::size_t getNumOfCols() const;
    std::size_t getPolySize(LVRef basicVar) const;
    Real getCoeff(LVRef basicVar, LVRef nonBasicVar) const;
    column_t const & getColumn(LVRef nonBasicVar) const;
    Row const & getRow(LVRef basicVar) const;
    rows_t const & getRows() const;

    void clear();
    void pivot(LVRef bv, LVRef nv);
    bool isBasic(LVRef v) const;
    bool isNonBasic(LVRef v) const;
    bool isQuasiBasic(LVRef v) const;

    bool isProcessed(LVRef v) const;

    void quasiToBasic(LVRef v);
    void basicToQuasi(LVRef v);

    // debug
    void print() const;
    bool checkConsistency() const;
    std::vector<LVRef> getNonBasicVars() const;

protected:
    // using vars_t = std::unordered_set<LVRef, LVRefHash>;
    using vars_t = std::set<LVRef, LVRefComp>;

private:
    enum class VarType : char { NONE, BASIC, NONBASIC, QUASIBASIC };

    void ensureTableauReadyFor(LVRef v);

    Row & getMutableRow(LVRef basicVar);
    void addRow(LVRef v, std::unique_ptr<Row> row);
    std::unique_ptr<Row> removeRow(LVRef v);
    void moveRowFromTo(LVRef from, LVRef to);
    void moveColFromTo(LVRef from, LVRef to);
    void addRowToColumn(LVRef row, LVRef col) {
        assert(cols[col.x]);
        cols[col.x]->addRow(row);
    }
    void removeRowFromColumn(LVRef row, LVRef col) {
        assert(cols[col.x]);
        cols[col.x]->removeRow(row);
    }
    void clearColumn(LVRef col) {
        assert(cols[col.x]);
        cols[col.x]->clear();
    }
    void normalizeRow(LVRef row);
    // Substitutes `var`, whose coefficient in `row` is `coeff` (already removed from `row`), by the row `varRow`
    template<typename ADD, typename REM>
    void substitute(Row & row, FastInteger const & coeff, Row const & varRow, ADD informAdded, REM informRemoved);

    std::vector<std::unique_ptr<column_t>> cols;
    rows_t rows;

    std::vector<VarType> varTypes;

    Row::terms_t tmp_storage;
};
} // namespace opensmt

#endif // OPENSMT_TABLEAU_H
