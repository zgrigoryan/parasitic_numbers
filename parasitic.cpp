// Compile with: g++ -o parasitic parasitic.cpp -std=c++11 
// also can use optimization flags like -O2 (how i did it)
// g++ -std=c++17 parasitic.cpp -o parasitic -O2
// Usage: ./parasitic
// Then input the suffix (e.g. 89) and press Enter.
#include <iostream>
#include <string>
#include <stdexcept>
#include <cctype>
#include <utility>

using u128 = unsigned __int128;
using u64  = unsigned long long;

static std::string ltrim_zeros_keep_one(const std::string& s) {
    size_t i = 0;
    while (i + 1 < s.size() && s[i] == '0') ++i;
    return s.substr(i);
}

static std::string pad_left(const std::string& s, size_t width, char fill='0') {
    if (s.size() >= width) return s;
    return std::string(width - s.size(), fill) + s;
}

// num is decimal string >= small. Returns num - small.
static std::string sub_small(std::string num, u64 small) {
    if (small == 0) return num;

    // subtract small digit-by-digit from the end
    int i = (int)num.size() - 1;
    u64 carry = small;

    while (carry > 0 && i >= 0) {
        int digit = num[i] - '0';
        int sub = (int)(carry % 10);
        carry /= 10;

        digit -= sub;
        if (digit < 0) {
            digit += 10;
            // need to borrow 1 from the next decimal place of "carry",
            // but since carry is stored in base-10 chunks already,
            // we implement borrow by adding 1 to carry's next place.
            // Easiest: propagate a borrow through num directly.
            int j = i - 1;
            while (j >= 0 && num[j] == '0') {
                num[j] = '9';
                --j;
            }
            if (j < 0) throw std::runtime_error("sub_small underflow (num < small).");
            num[j] = char(num[j] - 1);
        }
        num[i] = char('0' + digit);
        --i;
    }

    return ltrim_zeros_keep_one(num);
}

// Multiply decimal string by small integer m.
static std::string mul_small(const std::string& num, u64 m) {
    if (m == 0) return "0";
    if (num == "0") return "0";

    std::string out;
    out.reserve(num.size() + 32);

    u64 carry = 0;
    for (int i = (int)num.size() - 1; i >= 0; --i) {
        u64 d = (u64)(num[i] - '0');
        u128 prod = (u128)d * (u128)m + (u128)carry;
        u64 digit = (u64)(prod % 10);
        carry = (u64)(prod / 10);
        out.push_back(char('0' + digit));
    }
    while (carry > 0) {
        out.push_back(char('0' + (carry % 10)));
        carry /= 10;
    }
    std::reverse(out.begin(), out.end());
    return ltrim_zeros_keep_one(out);
}

// Divide decimal string by small integer d. Returns {quotient, remainder}.
static std::pair<std::string, u64> div_small(const std::string& num, u64 d) {
    if (d == 0) throw std::invalid_argument("Division by zero.");

    std::string q;
    q.reserve(num.size());

    u64 rem = 0;
    for (char c : num) {
        u64 digit = (u64)(c - '0');
        u128 cur = (u128)rem * 10 + digit;
        u64 qdigit = (u64)(cur / d);
        rem = (u64)(cur % d);
        q.push_back(char('0' + qdigit));
    }
    q = ltrim_zeros_keep_one(q);
    return {q, rem};
}

static u64 parse_u64_strict(const std::string& s) {
    if (s.empty()) throw std::invalid_argument("Empty suffix.");
    u128 v = 0;
    for (char c : s) {
        if (!std::isdigit((unsigned char)c)) throw std::invalid_argument("Suffix must be digits only.");
        v = v * 10 + (c - '0');
        if (v > (u128)std::numeric_limits<u64>::max())
            throw std::invalid_argument("Suffix too large for this no-library version (won't fit u64).");
    }
    return (u64)v;
}

// compute 10^e as u64 (only if it fits)
static u64 pow10_u64(size_t e) {
    u128 r = 1;
    for (size_t i = 0; i < e; ++i) {
        r *= 10;
        if (r > (u128)std::numeric_limits<u64>::max())
            throw std::invalid_argument("10^len(suffix) too large for this no-library version.");
    }
    return (u64)r;
}

// Multiply a decimal word by small k, but keep exact length by left-padding with zeros if needed.
static std::string mul_small_fixed_len(const std::string& word, u64 k) {
    std::string prod = mul_small(word, k);
    // We’re working with digit-words (leading zeros allowed), so pad to word.size().
    if (prod.size() < word.size()) prod = pad_left(prod, word.size(), '0');
    return prod;
}

static std::string find_parasitic_word_for_suffix(const std::string& suffixStr) {
    u64 k = parse_u64_strict(suffixStr);
    size_t i = suffixStr.size();

    if (k == 0) return "0"; // trivial

    u64 B = pow10_u64(i);

    // M = k*B - 1 (check overflow with u128)
    u128 M128 = (u128)k * (u128)B;
    if (M128 == 0 || M128 - 1 > (u128)std::numeric_limits<u64>::max())
        throw std::invalid_argument("Modulus too large for this no-library version.");
    u64 M = (u64)(M128 - 1);

    // Find smallest n >= 1 such that 10^n(mod M)=k.
    // This will happen within at most M steps (pigeonhole / cycle in mod arithmetic).
    u64 target = (u64)(k % M);
    u64 r = (u64)(10 % M);
    size_t n = 1;

    // special case if M == 1
    if (M == 1) {
        n = 1;
    } else {
        while (r != target) {
            r = (u64)(((u128)r * 10) % M);
            ++n;
            if (n > (size_t)M + 1) {
                throw std::runtime_error("No solution found (unexpected for many suffixes).");
            }
        }
    }

    // Build A = 10^n - k as a string: "1" + n zeros, then subtract k.
    std::string A = "1" + std::string(n, '0'); // 10^n
    A = sub_small(A, k);                        // 10^n - k

    // Numerator = k * (10^n - k)
    std::string numerator = mul_small(A, k);

    // P = numerator / M  (should divide evenly)
    auto [P, rem] = div_small(numerator, M);
    if (rem != 0) throw std::runtime_error("Division not exact; something went wrong.");

    // P must fit in n digits (as a word). Pad with leading zeros to exactly n digits.
    if (P.size() > n) throw std::runtime_error("Prefix longer than n digits (unexpected).");
    std::string Pp = pad_left(P, n, '0');

    // word = P (n digits) + suffix
    std::string word = Pp + suffixStr;

    // Verify: k * word == suffix + P  (as digit-words of the same length)
    std::string lhs = mul_small_fixed_len(word, k);
    std::string rhs = suffixStr + Pp;
    if (lhs.size() < rhs.size()) lhs = pad_left(lhs, rhs.size(), '0');
    if (rhs.size() < lhs.size()) rhs = pad_left(rhs, lhs.size(), '0');
    if (lhs != rhs) throw std::runtime_error("Verification failed.");
    return word;
}

int main() {
    try {
        std::string suffix;
        std::cout << "Enter suffix: ";
        std::cin >> suffix; // e.g. 89 
        std::string w = find_parasitic_word_for_suffix(suffix);

        std::cout << "Suffix: " << suffix << "\n";
        std::cout << "Parasitic digit-word (may start with 0):\n";
        std::cout << w << "\n";
        std::cout << "Length: " << w.size() << "\n";
    } catch (const std::exception& e) {
        std::cerr << "Error: " << e.what() << "\n";
        return 1;
    }
    return 0;
}

/**
 * Suffix: 89
Parasitic digit-word (may start with 0):
010001123721766490616923249803348690864142038431284413979098775
143274525227553657714349926958085178109899988762782335093830767
501966513091358579615687155860209012248567254747724463422856500
7304191482189
Length: 202
 */
